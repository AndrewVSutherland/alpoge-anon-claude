import P.TranscendenceValuations.UltraproductPlaces.IntermediateField
import P.TranscendenceValuations.UltraproductPlaces.RingHomEqSupport
import P.TranscendenceValuations.UltraproductPlaces.TransitionMap
import P.TranscendenceValuations.UltraproductPlaces.Ideal
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit.TwoLeIdealMvPolynomialTrdegData
open MvPolynomial IntermediateField Filter FunctionFieldHeights
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] (S : TwoLeIdealMvPolynomialTrdegData k) {Ω : Type} [Field Ω] [Algebra k Ω]

theorem appIdentity_2 : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (y : S.ι → Ω), S.GeneralPositionImpl y ∧ S.detIdentity_2 y = ⊤ := by
  have := S.prime
  let A := S.R ⧸ S.I
  let Ω := FractionRing A
  let y : S.ι → Ω := fun i => algebraMap A Ω (Ideal.Quotient.mk S.I (X i))
  have hc : (aeval y : S.R →ₐ[k] Ω) =
      (IsScalarTower.toAlgHom k A Ω).comp (Ideal.Quotient.mkₐ k S.I) := by
    ext i; simp [y]; rfl
  refine ⟨Ω, inferInstance, inferInstance, y, ?_, ?_⟩
  · show RingHom.ker (aeval y : S.R →ₐ[k] Ω) = S.I
    rw [hc]
    ext p
    simp only [RingHom.mem_ker, AlgHom.coe_comp, Function.comp_apply,
      IsScalarTower.coe_toAlgHom']
    rw [← (algebraMap A Ω).map_zero, (IsFractionRing.injective A Ω).eq_iff,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  · have hA : ∀ a : A, algebraMap A Ω a ∈ S.detIdentity_2 y := by
      intro a
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      have : algebraMap A Ω (Ideal.Quotient.mk S.I p) = aeval y p := by
        rw [hc]; rfl
      rw [this]
      apply IntermediateField.algebra_adjoin_le_adjoin
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨p, rfl⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    exact div_mem (hA a) (hA b)
theorem subringInProof_3.eNNRealIdentity {S : TwoLeIdealMvPolynomialTrdegData k} {y : S.ι → Ω} (h : S.subringInProof_3 y) : S.subringInProof_3 (S.eNNRealIdentity y) := by
  intro P hP
  have h1 : bind₁ S.F P ∈ colLeSpan k y := h (S.maps P hP)
  simp only [colLeSpan, RingHom.mem_ker] at h1 ⊢
  rw [aeval_bind₁] at h1
  exact h1
theorem pushIdentity_2 (y : S.ι → Ω) : colLeSpan k (S.eNNRealIdentity y) = S.push (colLeSpan k y) := by
  ext P
  show aeval (S.eNNRealIdentity y) P = 0 ↔ aeval y (bind₁ S.F P) = 0
  rw [aeval_bind₁]
  rfl
theorem aevalEqIdeal_2 (Q : Ideal S.R) (P : MvPolynomial (Fin S.n) k) :
    aeval (fun i : Fin S.n => Ideal.Quotient.mk Q (X (Sum.inl i) : S.R)) P =
      Ideal.Quotient.mk Q (rename Sum.inl P) := by
  have e : (aeval fun i : Fin S.n => Ideal.Quotient.mk Q (X (Sum.inl i) : S.R)) =
      (Ideal.Quotient.mkₐ k Q).comp (rename Sum.inl) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  rw [e]
  simp

theorem isIntegralGtIdeal_2 (Q : Ideal S.R) (hQ : S.I ≤ Q) :
    Algebra.IsIntegral (Algebra.adjoin k (Set.range fun i : Fin S.n =>
      Ideal.Quotient.mk Q (X (Sum.inl i) : S.R))) (S.R ⧸ Q) := by
  set x : Fin S.n → S.R ⧸ Q := fun i => Ideal.Quotient.mk Q (X (Sum.inl i)) with hx
  set B := Algebra.adjoin k (Set.range x) with hB
  let φ : MvPolynomial (Fin S.n) k →ₐ[k] B := aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hφ : (algebraMap B (S.R ⧸ Q)).comp φ.toRingHom =
      (Ideal.Quotient.mk Q).comp
        (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [φ]
      rfl
    · intro i
      simp [φ, x]
  have hgen : ∀ j : S.ι, IsIntegral B (Ideal.Quotient.mk Q (X j : S.R)) := by
    rintro (i | j)
    · exact isIntegral_algebraMap (R := B) (A := S.R ⧸ Q)
        (x := ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      refine ⟨χ.map φ.toRingHom, hm.map _, ?_⟩
      rw [Polynomial.eval₂_map, hφ]
      have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hQ hχ)
      rw [Polynomial.hom_eval₂] at h0
      exact h0
  refine ⟨fun a => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction r using MvPolynomial.induction_on with
  | C c =>
    exact isIntegral_algebraMap (R := B) (A := S.R ⧸ Q) (x := algebraMap k B c)
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p j hp => rw [map_mul]; exact hp.mul (hgen j)

theorem trdegIff (Q : Ideal S.R) [Q.IsPrime] (hQ : S.I ≤ Q) :
    Q = S.I ↔ Algebra.trdeg k (S.R ⧸ Q) = S.n := by
  have := S.prime
  have hint := isIntegralGtIdeal_2 S Q hQ
  set x : Fin S.n → S.R ⧸ Q := fun i => Ideal.Quotient.mk Q (X (Sum.inl i)) with hx
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) (S.R ⧸ Q) :=
    Algebra.IsIntegral.isAlgebraic
  have : FaithfulSMul k (S.R ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective k _).mpr (algebraMap k _).injective
  have hle : Algebra.trdeg k (S.R ⧸ Q) ≤ S.n :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range x)).trans
      (Cardinal.mk_range_le.trans (by simp))
  constructor
  · intro hMvPolynomialIdentity_15
    have hind : AlgebraicIndependent k x := by
      refine algebraicIndependent_iff.mpr fun P hP => S.indep P ?_
      rw [← hMvPolynomialIdentity_15]
      exact Ideal.Quotient.eq_zero_iff_mem.mp ((aevalEqIdeal_2 S Q P).symm.trans hP)
    exact le_antisymm hle (by simpa using hind.cardinalMk_le_trdeg)
  · intro htrImpl
    have hbasis := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k x
      (by rw [htrImpl]; simp)
    have hind : AlgebraicIndependent k x := hbasis.1
    set x' : Fin S.n → S.R ⧸ S.I := fun i => Ideal.Quotient.mk S.I (X (Sum.inl i)) with hx'
    have hint' := isIntegralGtIdeal_2 S S.I le_rfl
    let J : Ideal (S.R ⧸ S.I) := Q.map (Ideal.Quotient.mk S.I)
    have hunder : J.under (Algebra.adjoin k (Set.range x')) = ⊥ := by
      refine eq_bot_iff.mpr fun b hb => ?_
      have hb2 : (b : S.R ⧸ S.I) ∈ (aeval (R := k) x').range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]
        exact b.2
      obtain ⟨P, hP⟩ := hb2
      have hPJ : Ideal.Quotient.mk S.I (rename Sum.inl P) ∈ J := by
        rw [← aevalEqIdeal_2 S S.I P]
        exact hP ▸ hb
      have hPQ := (Ideal.mem_quotient_iff_mem hQ).mp hPJ
      have hP0 : P = 0 := (algebraicIndependent_iff.mp hind) P
        ((aevalEqIdeal_2 S Q P).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hPQ))
      refine Ideal.mem_bot.mpr (Subtype.ext ?_)
      rw [← hP]
      simp [hP0]
    have hJImpl : J = ⊥ := Ideal.eq_bot_of_under_eq_bot hunder
    refine le_antisymm (fun r hr => ?_) hQ
    have hr' : Ideal.Quotient.mk S.I r ∈ J := Ideal.mem_map_of_mem _ hr
    rw [hJImpl, Ideal.mem_bot] at hr'
    exact Ideal.Quotient.eq_zero_iff_mem.mp hr'

theorem gEqZero {y : S.ι → Ω} (h : S.subringInProof_3 y) : S.GeneralPositionImpl y ↔ algebraicIndependentEqZero k (Set.range y) = S.n := by
  have : (colLeSpan k y).IsPrime := RingHom.ker_isPrime _
  rw [ValuationHeightToolkit.D.trdegIdentity y]
  exact trdegIff S (colLeSpan k y) h
theorem aevalMemO_10 {κ : Type} (O : ValuationSubring Ω) (hO : Over k O) (z : κ → Ω)
    (hz : ∀ i, z i ∈ O) (P : MvPolynomial κ k) : aeval z P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa [MvPolynomial.aeval_C] using hO c
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hz i)

theorem xMemO_10 (O : ValuationSubring Ω) (p : Polynomial Ω) (hp : p.Monic)
    (hc : ∀ n, p.coeff n ∈ O) (x : Ω) (hx : p.eval x = 0) : x ∈ O := by
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap O Ω)
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  have hint : IsIntegral O x := ⟨q, hqm, by rw [← Polynomial.eval_map, hq, hx]⟩
  have hvImpl : O.valuation.Integers O :=
    { hom_inj := Subtype.val_injective
      map_le_one := fun a => O.valuation_le_one a
      exists_of_le_one := fun r h => ⟨⟨r, O.mem_of_valuation_le_one r h⟩, rfl⟩ }
  exact (O.valuation_le_one_iff x).1 ((Valuation.mem_integer_iff _ _).1 (hvImpl.mem_of_integral hint))

theorem isIntegralAdjoin_6 {y : S.ι → Ω} (h : S.subringInProof_3 y) (i) : IsIntegral (Algebra.adjoin k (Set.range (S.eNNRealIdentity y))) (y i) := by
  rw [D.isIntegralIffMonic]
  intro O hA
  have hO : Over k O := fun c => hA _ (Subalgebra.algebraMap_mem _ c)
  have hF : ∀ i, O.valuation (S.eNNRealIdentity y i) ≤ 1 := fun i =>
    (O.valuation_le_one_iff _).2 (hA _ (Algebra.subset_adjoin ⟨i, rfl⟩))
  have valuationWithZero_4 := S.pole Ω y O hO h
  have h1 : valueGroupInProof O (fun i => aeval y (S.F (.inl i))) ≤ 1 :=
    Finset.sup_le fun i _ => hF (.inl i)
  rw [max_eq_left h1] at valuationWithZero_4
  have h2 : max 1 (valueGroupInProof O fun i => y (.inl i)) ≤ 1 :=
    calc _ ≤ max 1 (valueGroupInProof O fun i => y (.inl i)) ^ S.d :=
          le_self_pow (le_max_left _ _) (by have := S.two_le; omega)
      _ = 1 := valuationWithZero_4.symm
  have hinl : ∀ i, y (.inl i) ∈ O := fun i => (O.valuation_le_one_iff _).1
    ((Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans h2))
  rcases i with i | j
  · exact hinl i
  · obtain ⟨χ, hχ, hI⟩ := S.integral j
    have h0 := RingHom.mem_ker.1 (h hI)
    refine xMemO_10 O (χ.map (aeval fun i => y (.inl i)).toRingHom) (hχ.map _)
      (fun n => by rw [Polynomial.coeff_map]; exact aevalMemO_10 O hO _ hinl _) _ ?_
    rw [Polynomial.eval_map, ← h0]
    have hc : (aeval y).toRingHom.comp
        (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom =
          (aeval fun i => y (.inl i)).toRingHom :=
      RingHom.ext fun p => by simp [aeval_rename, Function.comp_def]
    have := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
      (aeval y).toRingHom (X (Sum.inr j))
    rw [hc] at this
    simpa using this.symm
theorem detIdentityBound_18 (y : S.ι → Ω) : S.detIdentity_2 (S.eNNRealIdentity y) ≤ S.detIdentity_2 y := by
  rw [detIdentity_2, adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  refine algebra_adjoin_le_adjoin k (Set.range y) ?_
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨S.F i, rfl⟩

theorem isAlgebraicDetIdentity {y : S.ι → Ω} (h : S.subringInProof_3 y) (i : S.ι) :
    IsAlgebraic (S.detIdentity_2 (S.eNNRealIdentity y)) (y i) :=
  (S.isIntegralAdjoin_6 h i).isAlgebraic.tower_top_of_subalgebra_le
    (B := (S.detIdentity_2 (S.eNNRealIdentity y)).toSubalgebra) (algebra_adjoin_le_adjoin k _)

theorem trdegIdentity_38 (K L : IntermediateField k Ω) (hKL : K ≤ L)
    (halg : ∀ x ∈ L, IsAlgebraic K x) : Algebra.trdeg k K = Algebra.trdeg k L := by
  have : Algebra.IsAlgebraic K (IntermediateField.extendScalars hKL) :=
    ⟨fun x => IntermediateField.isAlgebraic_iff.mpr (halg x.1 x.2)⟩
  have : FaithfulSMul k K :=
    (faithfulSMul_iff_algebraMap_injective k K).mpr (algebraMap k K).injective
  have : FaithfulSMul K (IntermediateField.extendScalars hKL) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap K _).injective
  have e := trdeg_add_eq k K (A := IntermediateField.extendScalars hKL)
  rw [trdeg_eq_zero (R := K) (A := IntermediateField.extendScalars hKL), add_zero] at e
  exact e

theorem rangeIdentity_198 {y : S.ι → Ω} (h : S.subringInProof_3 y) :
    algebraicIndependentEqZero k (Set.range (S.eNNRealIdentity y)) = algebraicIndependentEqZero k (Set.range y) := by
  refine trdegIdentity_38 _ _ (detIdentityBound_18 S y) fun x hx => ?_
  have hc : S.detIdentity_2 y ≤ (algebraicClosure (S.detIdentity_2 (S.eNNRealIdentity y)) Ω).restrictScalars k := by
    rw [detIdentity_2, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact mem_algebraicClosure_iff.mpr (isAlgebraicDetIdentity S h i)
  exact mem_algebraicClosure_iff.mp (hc hx)

theorem generalPositionIff {y : S.ι → Ω} (h : S.subringInProof_3 y) : S.GeneralPositionImpl (S.eNNRealIdentity y) ↔ S.GeneralPositionImpl y := by
  rw [S.gEqZero h.eNNRealIdentity, S.gEqZero h, rangeIdentity_198 S h]
theorem algebraMapIdentity_176 {T A K : Type} [CommRing T] [CommRing A] [IsDomain A] [Algebra T A]
    [Algebra.IsIntegral T A] [Field K] [IsAlgClosed K] (ζ : T →+* K)
    (hkerImpl : RingHom.ker (algebraMap T A) ≤ RingHom.ker ζ) :
    ∃ h : A →+* K, h.comp (algebraMap T A) = ζ := by
  classical
  set P := RingHom.ker ζ with hPdef
  have : P.IsPrime := RingHom.ker_isPrime ζ
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal A)
    (by
      intro t ht
      apply hkerImpl
      simpa [Ideal.mem_comap, RingHom.mem_ker] using ht)
  have := hQ
  have : Q.LiesOver P := ⟨hQP.symm⟩
  letI : Algebra (T ⧸ P) K := (RingHom.kerLift ζ).toAlgebra
  have : Module.IsTorsionFree (T ⧸ P) K :=
    (Module.isTorsionFree_iff_algebraMap_injective).2 (RingHom.kerLift_injective ζ)
  have : Module.IsTorsionFree (T ⧸ P) (A ⧸ Q) :=
    (Module.isTorsionFree_iff_algebraMap_injective).2
      ((faithfulSMul_iff_algebraMap_injective _ _).1 inferInstance)
  have : Algebra.IsAlgebraic (T ⧸ P) (A ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let g : (A ⧸ Q) →ₐ[T ⧸ P] K := IsAlgClosed.lift
  refine ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext t
  have h1 : Ideal.Quotient.mk Q (algebraMap T A t) =
      algebraMap (T ⧸ P) (A ⧸ Q) (Ideal.Quotient.mk P t) := rfl
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1, AlgHom.commutes]
  rfl

theorem gEqInl [IsAlgClosed Ω] {z : S.ι → Ω} (h : S.subringInProof_3 z) : ∃ y, S.subringInProof_3 y ∧ S.eNNRealIdentity y = z := by
  classical
  obtain ⟨hValuePos_44, _, _, y0Impl, hy0, -⟩ := S.appIdentity_2
  have hSubringIdentity_63 : S.subringInProof_3 y0Impl := hy0.ge
  have hgen1 : S.GeneralPositionImpl (S.eNNRealIdentity y0Impl) := (S.generalPositionIff hSubringIdentity_63).2 hy0
  set B := Algebra.adjoin k (Set.range (S.eNNRealIdentity y0Impl)) with hB
  let w : S.ι → B := fun i => ⟨S.eNNRealIdentity y0Impl i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let φ : S.R →ₐ[k] B := aeval w
  have hφ : ∀ t, ((φ t : B) : hValuePos_44) = aeval (S.eNNRealIdentity y0Impl) t := by
    intro t
    have := congrArg (fun f : S.R →ₐ[k] hValuePos_44 => f t) (MvPolynomial.comp_aeval (R := k) w B.val)
    simpa [φ, w, Function.comp_def] using this
  have hsurj : Function.Surjective φ := by
    intro b
    have hb : (b : hValuePos_44) ∈ (aeval (S.eNNRealIdentity y0Impl) : S.R →ₐ[k] hValuePos_44).range := by
      rw [MvPolynomial.aeval_range]; exact b.2
    obtain ⟨t, ht⟩ := hb
    exact ⟨t, Subtype.ext ((hφ t).trans ht)⟩
  letI : Algebra S.R B := φ.toRingHom.toAlgebra
  letI : Algebra S.R hValuePos_44 := (B.val.comp φ).toRingHom.toAlgebra
  have : IsScalarTower S.R B hValuePos_44 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral S.R B := Algebra.isIntegral_of_surjective hsurj
  have hcoe : ∀ t, algebraMap S.R hValuePos_44 t = aeval (S.eNNRealIdentity y0Impl) t := hφ
  have hint : ∀ i, y0Impl i ∈ integralClosure S.R hValuePos_44 := fun i =>
    isIntegral_trans (R := S.R) (A := B) (y0Impl i) (S.isIntegralAdjoin_6 hSubringIdentity_63 i)
  set A' := integralClosure S.R hValuePos_44
  obtain ⟨hh, hContDiffOnIdentity⟩ := algebraMapIdentity_176 (T := S.R) (A := A') (K := Ω) (aeval z).toRingHom (by
    intro t ht
    rw [RingHom.mem_ker] at ht ⊢
    have h0 : algebraMap S.R hValuePos_44 t = 0 := by
      rw [IsScalarTower.algebraMap_apply S.R A' hValuePos_44, ht, map_zero]
    rw [hcoe] at h0
    have : t ∈ colLeSpan k (S.eNNRealIdentity y0Impl) := RingHom.mem_ker.2 h0
    rw [hgen1] at this
    exact RingHom.mem_ker.1 (h this))
  have hζ : ∀ t, hh (algebraMap S.R A' t) = aeval z t := fun t => RingHom.congr_fun hContDiffOnIdentity t
  let ψ : S.R →+* A' := eval₂Hom ((algebraMap S.R A').comp C) (fun i => ⟨y0Impl i, hint i⟩)
  have hψ : ∀ p, ((ψ p : A') : hValuePos_44) = aeval y0Impl p := by
    intro p
    have : (A'.val.toRingHom.comp ψ) = (aeval y0Impl : S.R →ₐ[k] hValuePos_44).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [ψ, hcoe]
      · intro i
        simp [ψ]
    exact RingHom.congr_fun this p
  have hy : ∀ p, aeval (fun i => hh ⟨y0Impl i, hint i⟩) p = hh (ψ p) := by
    intro p
    have : (aeval (fun i => hh ⟨y0Impl i, hint i⟩) : S.R →ₐ[k] Ω).toRingHom = hh.comp ψ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [ψ, hζ]
      · intro i
        simp [ψ]
    exact RingHom.congr_fun this p
  refine ⟨fun i => hh ⟨y0Impl i, hint i⟩, ?_, ?_⟩
  · intro p hp
    rw [colLeSpan, RingHom.mem_ker, hy]
    have : ψ p = 0 := Subtype.ext (by rw [hψ]; exact RingHom.mem_ker.1 (hSubringIdentity_63 hp))
    rw [this, map_zero]
  · funext i
    change aeval _ (S.F i) = z i
    rw [hy]
    have : ψ (S.F i) = algebraMap S.R A' (X i) := Subtype.ext (by
      rw [hψ]
      change _ = algebraMap S.R hValuePos_44 (X i)
      rw [hcoe, aeval_X]
      rfl)
    rw [this, hζ, aeval_X]
theorem aevalEqZero_189 (i : S.ι) :
    ∃ (N : ℕ) (q : Fin N → S.R), ∀ (y : S.ι → Ω), S.subringInProof_3 y → y i ^ N + ∑ m : Fin N, aeval (S.eNNRealIdentity y) (q m) * y i ^ (m : ℕ) = 0 := by
  obtain ⟨Ω₀, _, _, y₀, hg, -⟩ := S.appIdentity_2
  have hon : S.subringInProof_3 y₀ := hg.ge
  obtain ⟨p, hpmImpl, hp⟩ := S.isIntegralAdjoin_6 hon i
  have hc : ∀ m, ∃ q : S.R, aeval (S.eNNRealIdentity y₀) q = (p.coeff m : Ω₀) := by
    intro m
    have h : (p.coeff m : Ω₀) ∈ (aeval (R := k) (S.eNNRealIdentity y₀)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff m).2
    exact h
  choose q hq using hc
  refine ⟨p.natDegree, fun m => q m, fun y hy => ?_⟩
  set Q : S.R := X i ^ p.natDegree + ∑ m : Fin p.natDegree, bind₁ S.F (q m) * X i ^ (m : ℕ)
    with hQ
  have hMvPolynomialIdentity_10 : aeval y₀ Q =
      y₀ i ^ p.natDegree + ∑ m : Fin p.natDegree, aeval (S.eNNRealIdentity y₀) (q m) * y₀ i ^ (m : ℕ) := by
    simp only [hQ, map_add, map_pow, map_sum, map_mul, aeval_X, aeval_bind₁]
    rfl
  have logHeightLeFinrank : aeval y Q =
      y i ^ p.natDegree + ∑ m : Fin p.natDegree, aeval (S.eNNRealIdentity y) (q m) * y i ^ (m : ℕ) := by
    simp only [hQ, map_add, map_pow, map_sum, map_mul, aeval_X, aeval_bind₁]
    rfl
  have h0 : aeval y₀ Q = 0 := by
    rw [hMvPolynomialIdentity_10]
    have h1 := hp
    rw [hpmImpl.as_sum] at h1
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Finset.sum_range] at h1
    simpa [hq] using h1
  have hI : Q ∈ S.I := hg ▸ (RingHom.mem_ker.2 h0)
  rw [← logHeightLeFinrank]
  exact RingHom.mem_ker.1 (hy hI)

theorem subringIdentity_49 (z : S.ι → Ω) : {y | S.subringInProof_3 y ∧ S.eNNRealIdentity y = z}.Finite := by
  have h : ∀ i, ∃ s : Set Ω, s.Finite ∧ ∀ y, S.subringInProof_3 y → S.eNNRealIdentity y = z → y i ∈ s := by
    intro i
    obtain ⟨N, q, hq⟩ := S.aevalEqZero_189 (Ω := Ω) i
    let P : Polynomial Ω := Polynomial.X ^ N +
      ∑ m : Fin N, Polynomial.C (aeval z (q m)) * Polynomial.X ^ (m : ℕ)
    have hP : P.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
    refine ⟨{x | P.IsRoot x}, Polynomial.finite_setOfPred_isRoot hP.ne_zero,
      fun y hy hz => ?_⟩
    have h2 := hq y hy
    subst hz
    show P.IsRoot (y i)
    rw [Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    exact h2
  choose s hs hmem using h
  refine (Set.Finite.pi (t := s) (fun i => hs i)).subset ?_
  rintro y ⟨hy, hz⟩
  exact Set.mem_univ_pi.2 fun i => hmem i y hy hz

theorem sMembership (l : ℕ) (z : S.ι → Ω) : {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[l] y = z}.Finite := by
  induction l with
  | zero => exact (Set.finite_singleton z).subset fun y hy => hy.2
  | succ l ih =>
    refine (ih.biUnion fun w _ => S.subringIdentity_49 w).subset ?_
    rintro y ⟨hy, hz⟩
    rw [Function.iterate_succ_apply] at hz
    exact Set.mem_biUnion (x := S.eNNRealIdentity y) ⟨hy.eNNRealIdentity, hz⟩ ⟨hy, rfl⟩
theorem trdegIdentity_21 {K : Type} [Field K] [Algebra k K] {E' E : IntermediateField k K}
    (hle : E' ≤ E) (halg : ∀ x ∈ E, IsAlgebraic E' x) :
    Algebra.trdeg k E' = Algebra.trdeg k E := by
  letI : Algebra E' E := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k E' E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E' E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic E' E := ⟨fun x =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom E' E K) (algebraMap E K).injective).mp
      (halg x x.2)⟩
  have key := _root_.trdeg_add_eq k E' (A := E)
  rw [_root_.trdeg_eq_zero (R := E') (A := E), add_zero] at key
  exact key

theorem isIntegralInProof_113 {K : Type} [Field K] [Algebra k K] {A : Subalgebra k K}
    {E : IntermediateField k K} (hle : A ≤ E.toSubalgebra) {x : K} (hx : IsIntegral A x) :
    IsIntegral E x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion hle).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem pushIff_2 {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) : S.IsPrimeTrdegCondition (S.push D) ↔ S.IsPrimeTrdegCondition D := by
  have hI : S.I ≤ S.push D := fun P hP => h' (S.maps P hP)
  have hp : (S.push D).IsPrime := by
    have := h
    exact Ideal.comap_isPrime _ _
  suffices e : Algebra.trdeg k (S.R ⧸ S.push D) = Algebra.trdeg k (S.R ⧸ D) by
    unfold IsPrimeTrdegCondition
    rw [e]
    exact ⟨fun H => ⟨h, h', H.2.2⟩, fun H => ⟨hp, hI, H.2.2⟩⟩
  haveI := h
  let K := FractionRing (S.R ⧸ D)
  let y : S.ι → K := fun i => algebraMap (S.R ⧸ D) K (Ideal.Quotient.mk D (X i))
  have hay : ∀ P : S.R, aeval y P = algebraMap (S.R ⧸ D) K (Ideal.Quotient.mk D P) := by
    intro P
    have hh : (aeval y : S.R →ₐ[k] K) =
        (IsScalarTower.toAlgHom k (S.R ⧸ D) K).comp (Ideal.Quotient.mkₐ k D) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [y]
    rw [hh]
    rfl
  have hy : colLeSpan k y = D := by
    ext P
    simp only [colLeSpan, RingHom.mem_ker, hay]
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hy' : colLeSpan k (S.eNNRealIdentity y) = S.push D := by
    ext P
    simp only [colLeSpan, RingHom.mem_ker]
    show aeval (fun i => aeval y (S.F i)) P = 0 ↔ bind₁ S.F P ∈ D
    rw [← MvPolynomial.aeval_bind₁, hay, IsFractionRing.to_map_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  have hon : S.subringInProof_3 y := by
    unfold subringInProof_3
    rw [hy]
    exact h'
  have t1 := ValuationHeightToolkit.D.trdegIdentity (k := k) y
  have t2 := ValuationHeightToolkit.D.trdegIdentity (k := k) (S.eNNRealIdentity y)
  rw [hy] at t1
  rw [hy'] at t2
  rw [← t1, ← t2]
  have hsub : Algebra.adjoin k (Set.range (S.eNNRealIdentity y)) ≤ (adjoin k (Set.range y)).toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hm : S.eNNRealIdentity y i ∈ Algebra.adjoin k (Set.range y) := by
      rw [← MvPolynomial.aeval_range]
      exact ⟨S.F i, rfl⟩
    exact algebra_adjoin_le_adjoin k _ hm
  have hsubImpl : Algebra.adjoin k (Set.range (S.eNNRealIdentity y)) ≤
      (adjoin k (Set.range (S.eNNRealIdentity y))).toSubalgebra := algebra_adjoin_le_adjoin k _
  apply trdegIdentity_21 (adjoin_le_iff.mpr fun _ hx => hsub (Algebra.subset_adjoin hx))
  intro x hx
  have hle : adjoin k (Set.range y) ≤
      (algebraicClosure (adjoin k (Set.range (S.eNNRealIdentity y))) K).restrictScalars k := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact mem_algebraicClosure_iff.mpr
      (isIntegralInProof_113 hsubImpl (S.isIntegralAdjoin_6 hon i)).isAlgebraic
  exact mem_algebraicClosure_iff.mp (hle hx)
theorem appIdentityIntermediateFieldMem {g : S.R} (hg : g ∉ S.I) : {D | S.IsPrimeTrdegCondition D ∧ g ∈ D}.Finite := by
  obtain ⟨Ω, _, _, y, hy, htop⟩ := S.appIdentity_2
  have hfd : ∀ E : IntermediateField k Ω, E = ⊤ → FiniteDimensional E Ω := by
    rintro E rfl
    exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_top]; norm_num)
  have htd : ∀ E : IntermediateField k Ω, E = ⊤ →
      Algebra.trdeg k E = Algebra.trdeg k Ω := by
    rintro E rfl
    exact IntermediateField.topEquiv.trdeg_eq
  have _ : FiniteDimensional (adjoin k (Set.range y)) Ω := hfd _ htop
  have htrImpl : Algebra.trdeg k Ω = S.n := by
    rw [← htd _ htop]
    exact (S.gEqZero hy.ge).1 hy
  have hg' : aeval y g ≠ 0 := fun h0 => hg (hy ▸ (RingHom.mem_ker).2 h0)
  have hfin := (placeDistinct_6 y hg').image
    (fun v : PlaceImpl k Ω => {P : S.R | (valuationSubringInProof_12 v).valuation (aeval y P) < 1})
  refine Set.Finite.of_finite_image (f := fun D : Ideal S.R => (D : Set S.R)) (hfin.subset ?_)
    SetLike.coe_injective.injOn
  rintro _ ⟨D, ⟨hD, hDiscrEqOne⟩, rfl⟩
  obtain ⟨O, hO⟩ := ValuationHeightToolkit.D.isMaximalIffAlgebraMap y hD.1 (hy.le.trans hD.2.1)
  obtain ⟨v, elimInrSubfield, hvImpl⟩ := valuationSubringIdentity_8 y O D hO (hD.2.2.trans htrImpl.symm)
  refine ⟨v, ⟨hvImpl, ?_⟩, ?_⟩
  · have h1 : (valuationSubringInProof_12 v).valuation (aeval y g) < 1 := elimInrSubfield ▸ (hO.2.2 g).1 hDiscrEqOne
    have h2 : v.val (aeval y g) < 1 :=
      (Valuation.isEquiv_valuation_valuationSubring v.val).lt_one_iff_lt_one.2 h1
    intro h0
    have h3 := v.aevalEqC hg'
    rw [h0] at h3
    rw [h3] at h2
    simp at h2
  · ext P
    show (valuationSubringInProof_12 v).valuation (aeval y P) < 1 ↔ P ∈ D
    rw [elimInrSubfield]
    exact (hO.2.2 P).symm
theorem trdegIdentity_26 {K A B : Type} [Field K] [CommRing A] [CommRing B] [IsDomain B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B] [FaithfulSMul A B]
    [Algebra.IsIntegral A B] : Algebra.trdeg K B = Algebra.trdeg K A := by
  have : Nontrivial A := nontrivial_of_ne (0 : A) 1 (fun h => by
    have := congrArg (algebraMap A B) h
    simp at this)
  have : Algebra.IsAlgebraic A B := Algebra.IsIntegral.isAlgebraic
  rw [← trdeg_add_eq K A (A := B), trdeg_eq_zero (R := A) (A := B), add_zero]

theorem idealEqAeval_5 {K σ : Type} [Field K] (I : Ideal (MvPolynomial σ K))
    (p : MvPolynomial σ K) :
    Ideal.Quotient.mk I p = aeval (fun i => Ideal.Quotient.mk I (X i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp; rfl
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X]

theorem polynomialEqAeval_17 {K Q : Type} [Field K] [CommRing Q] [Algebra K Q]
    {n : ℕ} (j : Fin n) (v : Fin n → Q) (p : MvPolynomial (Fin n) K) :
    Polynomial.eval₂ (aeval fun i : {b // b ≠ j} => v i).toRingHom (v j)
      (optionEquivLeft K {b // b ≠ j} (rename (Equiv.optionSubtypeNe j).symm p)) = aeval v p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval₂_mul, hp, rename_X]
    by_cases h : i = j
    · subst h; simp [optionEquivLeft_X_none]
    · simp [Equiv.optionSubtypeNe_symm_of_ne h, optionEquivLeft_X_some]

theorem pEqZero_46 {K : Type} [Field K] {n : ℕ} {j : Fin n}
    {f : MvPolynomial (Fin n) K} (hj : f.degreeOf j ≠ 0) (p : MvPolynomial {b // b ≠ j} K)
    (h : f ∣ rename Subtype.val p) : p = 0 := by
  classical
  obtain ⟨c, hc⟩ := h
  by_contra hp
  have h0 : rename Subtype.val p ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (rename_injective _ Subtype.val_injective)]
  have hf : f ≠ 0 := by rintro rfl; rw [zero_mul] at hc; exact h0 hc
  have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact h0 hc
  have h1 : (rename Subtype.val p).degreeOf j = 0 := by
    by_contra hNeInProof
    obtain ⟨i, -, hi⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hNeInProof)
    exact i.2 hi
  rw [hc, degreeOf_mul_eq hf hc0] at h1
  omega

theorem algebraicIndependentGtIdeal_3 {K : Type} [Field K] {n : ℕ} {j : Fin n} {f : MvPolynomial (Fin n) K}
    (hj : f.degreeOf j ≠ 0) : AlgebraicIndependent K
      (fun i : {b // b ≠ j} => Ideal.Quotient.mk (Ideal.span {f}) (X i.1)) := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro p hp
  apply pEqZero_46 hj p
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, idealEqAeval_5,
    aeval_rename]
  exact hp

theorem isAlgebraicGtIdeal {K : Type} [Field K] {n : ℕ} {j : Fin n} {f : MvPolynomial (Fin n) K}
    (hj : f.degreeOf j ≠ 0) :
    IsAlgebraic (Algebra.adjoin K (Set.range
      (fun i : {b // b ≠ j} => Ideal.Quotient.mk (Ideal.span {f}) (X i.1))))
      (Ideal.Quotient.mk (Ideal.span {f}) (X j)) := by
  classical
  let x : {b // b ≠ j} → MvPolynomial (Fin n) K ⧸ Ideal.span {f} :=
    fun i => Ideal.Quotient.mk (Ideal.span {f}) (X i.1)
  have hind : AlgebraicIndependent K x := algebraicIndependentGtIdeal_3 hj
  let A₀ := Algebra.adjoin K (Set.range x)
  let φ : MvPolynomial {b // b ≠ j} K →ₐ[K] A₀ :=
    aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hcomp : A₀.val.comp φ = aeval x := MvPolynomial.algHom_ext fun i => by simp [φ]
  have key : ∀ p, ((φ p : A₀) : MvPolynomial (Fin n) K ⧸ Ideal.span {f}) = aeval x p :=
    fun p => by rw [← hcomp]; rfl
  have hφ : Function.Injective φ := by
    intro a b hab
    apply hind
    rw [← key, ← key, hab]
  have hf : f ≠ 0 := by rintro rfl; simp at hj
  let G := optionEquivLeft K {b // b ≠ j} (rename (Equiv.optionSubtypeNe j).symm f)
  have hG : G ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (AlgEquiv.injective _),
      map_eq_zero_iff _ (rename_injective _ (Equiv.injective _))]
    exact hf
  refine ⟨G.map φ.toRingHom, (Polynomial.map_ne_zero_iff hφ).mpr hG, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hr : (algebraMap A₀ (MvPolynomial (Fin n) K ⧸ Ideal.span {f})).comp φ.toRingHom =
      (aeval x).toRingHom := RingHom.ext fun p => key p
  rw [hr]
  have h2 := polynomialEqAeval_17 (K := K) j
    (fun i => Ideal.Quotient.mk (Ideal.span {f}) (X i)) f
  rw [← idealEqAeval_5, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton_self f)] at h2
  exact h2

theorem trdegEqN_5 {K : Type} [Field K] {n : ℕ} (f : MvPolynomial (Fin n) K)
    (hf : Prime f) :
    Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ Ideal.span {f}) + 1 = n := by
  classical
  have rEqZero := hf.ne_zero
  obtain ⟨j, hj⟩ : ∃ j, f.degreeOf j ≠ 0 := by
    by_contra! h
    have hvImpl : f.vars = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      (mem_vars_iff_degreeOf_ne_zero.mp hi) (h i)
    rw [vars_eq_empty_iff_eq_C] at hvImpl
    apply hf.not_isUnit
    rw [hvImpl]
    refine IsUnit.map C (IsUnit.mk0 _ ?_)
    intro h0
    rw [h0, C_0] at hvImpl
    exact rEqZero hvImpl
  have : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime rEqZero).mpr hf
  have hind := algebraicIndependentGtIdeal_3 (K := K) hj
  have hbasis : IsTranscendenceBasis K
      (fun i : {b // b ≠ j} => Ideal.Quotient.mk (Ideal.span {f}) (X i.1)) := by
    rw [hind.isTranscendenceBasis_iff_isAlgebraic]
    constructor
    intro a
    apply IsAlgebraic.adjoin_of_forall_isAlgebraic
      (s := Set.range fun i : Fin n => Ideal.Quotient.mk (Ideal.span {f}) (X i))
    · rintro _ ⟨⟨i, rfl⟩, hnt⟩
      by_cases hij : i = j
      · subst hij; exact isAlgebraicGtIdeal hj
      · exact absurd ⟨⟨i, hij⟩, rfl⟩ hnt
    · have hmem : a ∈ Algebra.adjoin K
          (Set.range fun i : Fin n => Ideal.Quotient.mk (Ideal.span {f}) (X i)) := by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨p, (idealEqAeval_5 _ p).symm⟩
      exact isAlgebraic_algebraMap (⟨a, hmem⟩ : Algebra.adjoin K _)
  rw [← hbasis.cardinalMk_eq_trdeg, Cardinal.mk_fintype]
  have hc : Fintype.card {b // b ≠ j} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  rw [hc]
  have := j.pos
  norm_cast
  omega

theorem trdegEqN_2 {K : Type} [Field K] {n : ℕ} (q : Ideal (MvPolynomial (Fin n) K))
    [q.IsPrime] (hq : q.height = 1) : Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ q) + 1 = n := by
  have hp : q.IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hq
  obtain ⟨f, rfl⟩ := hp.principal
  have hq0Impl : Ideal.span {f} ≠ ⊥ := Ideal.ne_bot_of_height_eq_one hq
  have rEqZero : f ≠ 0 := by simpa using hq0Impl
  exact trdegEqN_5 f ((Ideal.span_singleton_prime rEqZero).mp inferInstance)

theorem trdegEqN_4 {K : Type} [Field K] {n : ℕ} {B : Type} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] [Algebra K B] (φ : MvPolynomial (Fin n) K →ₐ[K] B)
    (hφ : Function.Injective φ) (hi : φ.toRingHom.IsIntegral) (IsIntegralIsIntegralAlgebraMap : Ideal B) [IsIntegralIsIntegralAlgebraMap.IsPrime]
    (h1 : IsIntegralIsIntegralAlgebraMap.height ≤ 1) (h0 : IsIntegralIsIntegralAlgebraMap ≠ ⊥) : Algebra.trdeg K (B ⧸ IsIntegralIsIntegralAlgebraMap) + 1 = n := by
  letI := φ.toRingHom.toAlgebra
  haveI : IsScalarTower K (MvPolynomial (Fin n) K) B :=
    IsScalarTower.of_algebraMap_eq (fun c => (φ.commutes c).symm)
  haveI : FaithfulSMul (MvPolynomial (Fin n) K) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hφ
  haveI : Algebra.IsIntegral (MvPolynomial (Fin n) K) B := ⟨hi⟩
  let q := IsIntegralIsIntegralAlgebraMap.under (MvPolynomial (Fin n) K)
  have hq0Impl : q ≠ ⊥ := Ideal.under_ne_bot _ h0
  have coeffCondition_101 : q.height ≤ IsIntegralIsIntegralAlgebraMap.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown q IsIntegralIsIntegralAlgebraMap]
    exact le_self_add
  have hq1Impl : q.height = 1 := by
    have h0 : q.height ≠ 0 := by rwa [Ne, Ideal.height_eq_zero_iff_eq_bot]
    have := coeffCondition_101.trans h1
    exact le_antisymm this (Order.one_le_iff_ne_zero.mpr h0)
  rw [trdegIdentity_26 (A := MvPolynomial (Fin n) K ⧸ q)]
  exact trdegEqN_2 q hq1Impl

theorem trdegIdentity_43 (S : TwoLeIdealMvPolynomialTrdegData k) {g : S.R} (hg : g ∉ S.I) {D : Ideal S.R}
    (hD : D ∈ (S.I ⊔ Ideal.span {g}).minimalPrimes) : Algebra.trdeg k (S.R ⧸ D) + 1 = S.n := by
  classical
  have hID : S.I ≤ D := le_sup_left.trans hD.1.2
  have hDiscrEqOne : g ∈ D := (le_sup_right.trans hD.1.2) (Ideal.subset_span rfl)
  have : S.I.IsPrime := S.prime
  let φ : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ S.I :=
    (Ideal.Quotient.mkₐ k S.I).comp (rename Sum.inl)
  have hX : ∀ i, φ.toRingHom.IsIntegralElem (Ideal.Quotient.mk S.I (X i)) := by
    intro i
    rcases i with i | j
    · have : Ideal.Quotient.mk S.I (X (Sum.inl i)) = φ.toRingHom (X i) := by simp [φ]
      rw [this]; exact RingHom.isIntegralElem_map _
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      refine ⟨χ, hm, ?_⟩
      rw [show φ.toRingHom = (Ideal.Quotient.mk S.I).comp (rename Sum.inl).toRingHom from rfl,
        ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
      exact hχ
  have hi : φ.toRingHom.IsIntegral := by
    intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk S.I (C a) = φ.toRingHom (C a) := by
        simp only [φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.comp_apply, rename_C,
          Ideal.Quotient.mkₐ_eq_mk]
      rw [this]; exact RingHom.isIntegralElem_map _
    | add p q hp hq => rw [map_add]; exact RingHom.IsIntegralElem.add _ hp hq
    | mul_X p i hp => rw [map_mul]; exact RingHom.IsIntegralElem.mul _ hp (hX i)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact S.indep a (by simpa [φ, Ideal.Quotient.eq_zero_iff_mem] using ha)
  have : D.IsPrime := hD.1.1
  have hkerImpl : RingHom.ker (Ideal.Quotient.mk S.I) ≤ D := by rwa [Ideal.mk_ker]
  have : (D.map (Ideal.Quotient.mk S.I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hkerImpl
  have hDb0 : D.map (Ideal.Quotient.mk S.I) ≠ ⊥ := by
    intro h
    have : Ideal.Quotient.mk S.I g ∈ D.map (Ideal.Quotient.mk S.I) := Ideal.mem_map_of_mem _ hDiscrEqOne
    rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact hg this
  have hmapImpl : D.map (Ideal.Quotient.mkₐ k S.I) = D.map (Ideal.Quotient.mk S.I) := rfl
  rw [← (DoubleQuot.quotQuotEquivQuotOfLEₐ k hID).trdeg_eq, hmapImpl]
  exact trdegEqN_4 φ hinj hi _ (Ideal.map_height_le_one_of_mem_minimalPrimes hD) hDb0

theorem evalDistinct_3 {P : Ideal S.R} (hP : P.IsPrime) (h : S.I ≤ P) {g : S.R} (hg : g ∉ S.I) (hg' : g ∈ P) :
    ∃ D, S.IsPrimeTrdegCondition D ∧ g ∈ D ∧ D ≤ P := by
  obtain ⟨D, hD, polynomialInProof_117⟩ := Ideal.exists_minimalPrimes_le
    (show S.I ⊔ Ideal.span {g} ≤ P from sup_le h (by simpa [Ideal.span_le] using hg'))
  exact ⟨D, ⟨hD.1.1, le_sup_left.trans hD.1.2, trdegIdentity_43 S hg hD⟩,
    (le_sup_right.trans hD.1.2) (Ideal.subset_span rfl), polynomialInProof_117⟩
theorem aevalIdentity_881 (b : ℕ) {Λ : Type} [Field Λ] [Algebra k Λ] (y : S.ι → Λ)
    (P : S.R) :
    aeval y (((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) P) = aeval (S.eNNRealIdentity^[b] y) P := by
  induction b generalizing y with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', AlgHom.mul_apply, aeval_bind₁, Function.iterate_succ_apply]
    exact ih (S.eNNRealIdentity y)
theorem pushEqComap (b : ℕ) (D : Ideal S.R) :
    S.push^[b] D = D.comap ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) := by
  induction b generalizing D with
  | zero => ext P; simp
  | succ b ih =>
    ext P
    rw [Function.iterate_succ_apply, ih, Ideal.mem_comap, push, Ideal.mem_comap, Ideal.mem_comap,
      pow_succ', AlgHom.mul_apply]
theorem aevalEqPush (b : ℕ) (hb : 0 < b) : ∃ G : S.ι → S.R, (∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω),
    (fun i => aeval y (G i)) = S.eNNRealIdentity^[b] y) ∧ ∀ D, S.push^[b] D = D.comap (bind₁ G) := by
  refine ⟨fun i => ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) (X i), fun Λ _ _ y => ?_,
    fun D => ?_⟩
  · funext i
    rw [S.aevalIdentity_881 b y (X i), aeval_X]
  · have hG : (bind₁ fun i => ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) (X i)) =
        ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) := by
      ext i
      simp
    rw [hG, pushEqComap]
theorem algebraMapEqF_4 {A B K : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Field K] [IsAlgClosed K] (f : A →+* K)
    (hf : RingHom.ker (algebraMap A B) ≤ RingHom.ker f) :
    ∃ g : B →+* K, g.comp (algebraMap A B) = f := by
  classical
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f)
    (⊥ : Ideal B) (by
      show Ideal.comap (algebraMap A B) ⊥ ≤ _
      rw [← RingHom.ker_eq_comap_bot]; exact hf)
  have := hQ
  have : Q.LiesOver (RingHom.ker f) := ⟨hQp.symm⟩
  letI : Algebra (A ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have : Module.IsTorsionFree (A ⧸ RingHom.ker f) K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (RingHom.kerLift_injective f)
  have : Module.IsTorsionFree (A ⧸ RingHom.ker f) (B ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective _ _)
  have : Algebra.IsAlgebraic (A ⧸ RingHom.ker f) (B ⧸ Q) := inferInstance
  let φ : (B ⧸ Q) →ₐ[A ⧸ RingHom.ker f] K := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext a
  have h1 := φ.commutes (Ideal.Quotient.mk (RingHom.ker f) a)
  rw [Ideal.Quotient.algebraMap_mk_of_liesOver] at h1
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [h1]
  exact RingHom.kerLift_mk f a

theorem aevalEqPow_12 (l : ℕ) (x : S.ι → Ω) (i : S.ι) :
    aeval x ((bind₁ S.F)^[l] (X i)) = S.eNNRealIdentity^[l] x i := by
  induction l generalizing x with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, aeval_bind₁]
    exact ih (S.eNNRealIdentity x)

theorem subringEqY [IsAlgClosed Ω] (l : ℕ) {y : S.ι → Ω} (hy : S.subringInProof_3 y) :
    ∃ w, S.subringInProof_3 w ∧ S.eNNRealIdentity^[l] w = y := by
  induction l with
  | zero => exact ⟨y, hy, rfl⟩
  | succ l ih =>
    obtain ⟨w, hw, rfl⟩ := ih
    obtain ⟨w', hw', rfl⟩ := S.gEqInl hw
    exact ⟨w', hw', by rw [Function.iterate_succ_apply]⟩

theorem generalPositionIff_5 (l : ℕ) {w : S.ι → Ω} (h : S.subringInProof_3 w) :
    S.GeneralPositionImpl (S.eNNRealIdentity^[l] w) ↔ S.GeneralPositionImpl w := by
  induction l generalizing w with
  | zero => exact Iff.rfl
  | succ l ih => rw [Function.iterate_succ_apply, ih h.eNNRealIdentity, S.generalPositionIff h]

theorem aevalMemV_4 {ι : Type} (V : ValuationSubring Ω) (hV : Over k V) (x : ι → Ω)
    (hx : ∀ i, x i ∈ V) (P : MvPolynomial ι k) : aeval x P ∈ V := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hV a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hx i)

theorem aevalIdentity_517 {ι K : Type} [Field K] [Algebra k K] (V : ValuationSubring Ω)
    (hV : Over k V) (ρ : V →+* K) (hρ : ∀ c, ρ ⟨_, hV c⟩ = algebraMap k K c) (x : ι → Ω)
    (hx : ∀ i, x i ∈ V) (P : MvPolynomial ι k) (a : Ω) (ha : a ∈ V) (hP : aeval x P = a) :
    ρ ⟨a, ha⟩ = aeval (fun i => ρ ⟨x i, hx i⟩) P := by
  subst hP
  have key : ρ.comp ((aeval x).toRingHom.codRestrict V (aevalMemV_4 V hV x hx)) =
      (aeval fun i => ρ ⟨x i, hx i⟩ : MvPolynomial ι k →ₐ[k] K).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have e : (aeval x).toRingHom.codRestrict V (aevalMemV_4 V hV x hx) (C c) =
          ⟨_, hV c⟩ := Subtype.ext (by simp)
      rw [RingHom.comp_apply, e, hρ]
      simp
    · intro i
      have e : (aeval x).toRingHom.codRestrict V (aevalMemV_4 V hV x hx) (X i) =
          ⟨x i, hx i⟩ := Subtype.ext (by simp)
      rw [RingHom.comp_apply, e]
      simp
  exact RingHom.congr_fun key P

theorem vMembership_30 (l : ℕ) {w : S.ι → Ω} (h : S.subringInProof_3 w) (V : ValuationSubring Ω)
    (hV : Over k V) (hw : ∀ i, S.eNNRealIdentity^[l] w i ∈ V) (i : S.ι) : w i ∈ V := by
  induction l generalizing w i with
  | zero => exact hw i
  | succ l ih =>
    have h1 : ∀ j, S.eNNRealIdentity w j ∈ V := fun j =>
      ih h.eNNRealIdentity (by simpa only [Function.iterate_succ_apply] using hw) j
    refine (D.isIntegralIffMonic _ _).1 (S.isIntegralAdjoin_6 h i) V (fun a ha => ?_)
    refine Algebra.adjoin_induction (fun x hx => ?_) (fun c => hV c)
      (fun x y _ _ hx hy => add_mem hx hy) (fun x y _ _ hx hy => mul_mem hx hy) ha
    obtain ⟨j, rfl⟩ := hx
    exact h1 j

theorem isIntegralIff_12 (A : Subalgebra k Ω) (x : Ω) : IsIntegral A.toSubring x ↔ IsIntegral A x :=
  Iff.rfl

theorem subringEqValuation [IsAlgClosed Ω] (l : ℕ) {y : S.ι → Ω} (hy : S.GeneralPositionImpl y) (O : ValuationSubring Ω) (hO : Over k O)
    (z : S.ι → Ω) (hz : ∀ i, z i ∈ O) (hz' : ∀ P ∈ S.I, O.valuation (aeval z P) < 1)
    (h : ∀ i, O.valuation (S.eNNRealIdentity^[l] z i - y i) < 1) :
    ∃ y', S.subringInProof_3 y' ∧ S.eNNRealIdentity^[l] y' = y ∧ ∀ i, O.valuation (y' i - z i) < 1 := by
  classical
  obtain ⟨K, _, _, ρ, -, continuousInProof_99, hρ, hK⟩ := D.existsPresheafStalk O hO
  have : IsAlgClosed K := hK inferInstance
  have hUnfoldIdentity_10 : ∀ (a b : Ω) (ha : a ∈ O) (hb : b ∈ O),
      ρ ⟨a, ha⟩ = ρ ⟨b, hb⟩ ↔ O.valuation (a - b) < 1 := by
    intro a b ha hb
    rw [← sub_eq_zero, ← map_sub, hρ]
    rfl
  have hdiscInProof_2 : S.subringInProof_3 y := hy.symm.le
  obtain ⟨w, hw, hwy⟩ := S.subringEqY l hdiscInProof_2
  have hMem_25 : S.GeneralPositionImpl w := (S.generalPositionIff_5 l hw).1 (hwy ▸ hy)
  have submoduleInProof_679 : ∀ i, aeval w ((bind₁ S.F)^[l] (X i)) = y i := fun i => by
    rw [S.aevalEqPow_12, hwy]
  have hzO : ∀ P : S.R, aeval z P ∈ O := aevalMemV_4 O hO z hz
  have hyO : ∀ i, y i ∈ O := fun i => by
    have h1 : S.eNNRealIdentity^[l] z i - y i ∈ O := (O.valuation_le_one_iff _).1 (h i).le
    have h2 := hzO ((bind₁ S.F)^[l] (X i))
    rw [S.aevalEqPow_12] at h2
    have h3 := O.sub_mem h2 h1
    rwa [sub_sub_cancel] at h3
  obtain ⟨ζ, hζ⟩ : ∃ ζ : S.R →ₐ[k] K, ζ = aeval fun i => ρ ⟨z i, hz i⟩ := ⟨_, rfl⟩
  have hAevalIdentity_91 : ∀ P, ρ ⟨aeval z P, hzO P⟩ = ζ P := fun P => by
    rw [hζ]; exact aevalIdentity_517 O hO ρ continuousInProof_99 z hz P _ _ rfl
  have hMinimalPeriod_4 : ∀ P ∈ S.I, ζ P = 0 := fun P hP => by
    rw [← hAevalIdentity_91, hρ]; exact hz' P hP
  have aevalInProof_88 : ∀ i, ρ ⟨y i, hyO i⟩ = ζ ((bind₁ S.F)^[l] (X i)) := fun i => by
    rw [← hAevalIdentity_91, hUnfoldIdentity_10, S.aevalEqPow_12, Valuation.map_sub_swap]; exact h i
  set A : Subalgebra k Ω := (aeval y : S.R →ₐ[k] Ω).range with hA
  set A' : Subalgebra k Ω := (aeval w : S.R →ₐ[k] Ω).range with hA'
  have hAevalEqBy : ∀ a, a ∈ A ↔ ∃ P, aeval y P = a := fun a => AlgHom.mem_range _
  have hAevalIff_2 : ∀ a, a ∈ A' ↔ ∃ P, aeval w P = a := fun a => AlgHom.mem_range _
  have hABound_3 : ∀ a ∈ A, a ∈ A' := by
    intro a ha
    obtain ⟨P, rfl⟩ := (hAevalEqBy a).1 ha
    exact (hAevalIff_2 _).2 ⟨bind₁ (fun i => (bind₁ S.F)^[l] (X i)) P, by simp only [aeval_bind₁, submoduleInProof_679]⟩
  have hAO : ∀ a ∈ A, a ∈ O := fun a ha => by
    obtain ⟨P, rfl⟩ := (hAevalEqBy a).1 ha
    exact aevalMemV_4 O hO y hyO P
  have hcrit : ∀ x : Ω, (∀ V : ValuationSubring Ω, (∀ a ∈ A, a ∈ V) → x ∈ V) → IsIntegral A' x :=
    fun x hx => (D.isIntegralIffMonic A' x).2 fun V hV => hx V fun a ha => hV a (hABound_3 a ha)
  have hwA : ∀ i, IsIntegral A (w i) := fun i =>
    (D.isIntegralIffMonic A (w i)).2 fun V hV => S.vMembership_30 l hw V
      (fun c => hV _ (A.algebraMap_mem c))
      (fun j => by rw [hwy]; exact hV _ ((hAevalEqBy _).2 ⟨X j, aeval_X _ _⟩)) i
  have := S.normal
  let R : Subring Ω := A.toSubring
  have : IsIntegrallyClosed R := by
    have e : S.R ⧸ S.I ≃+* A := (Ideal.quotEquivOfEq hy.symm).trans
      (Ideal.quotientKerEquivRange (aeval y : S.R →ₐ[k] Ω)).toRingEquiv
    exact IsIntegrallyClosed.of_equiv (S := R) e
  have hRA : ∀ x, IsIntegral R x → ∀ V : ValuationSubring Ω, (∀ a ∈ A, a ∈ V) → x ∈ V :=
    fun x hx => (D.isIntegralIffMonic A x).1 ((isIntegralIff_12 A x).1 hx)
  let B := integralClosure A' Ω
  have hkerImpl : ∀ a ∈ RingHom.ker (aeval w : S.R →ₐ[k] Ω), ζ.toRingHom a = 0 := fun a ha => by
    have h4 : a ∈ colLeSpan k w := ha
    rw [hMem_25] at h4
    exact hMinimalPeriod_4 a h4
  let f : A' →+* K := (Ideal.Quotient.lift (RingHom.ker (aeval w : S.R →ₐ[k] Ω)) ζ.toRingHom
    hkerImpl).comp (Ideal.quotientKerEquivRange (aeval w : S.R →ₐ[k] Ω)).symm.toRingEquiv.toRingHom
  have hAeval : ∀ (a : Ω) (ha : a ∈ A') (P : S.R), aeval w P = a → f ⟨a, ha⟩ = ζ P := by
    rintro a ha P rfl
    have e : (⟨aeval w P, ha⟩ : A') =
        Ideal.quotientKerEquivRange (aeval w : S.R →ₐ[k] Ω) (Ideal.Quotient.mk _ P) :=
      Subtype.ext rfl
    show (Ideal.Quotient.lift _ ζ.toRingHom hkerImpl)
      ((Ideal.quotientKerEquivRange (aeval w : S.R →ₐ[k] Ω)).symm ⟨aeval w P, ha⟩) = ζ P
    rw [e, AlgEquiv.symm_apply_apply]
    exact Ideal.Quotient.lift_mk _ _ _
  have hRingHomEqBy_2 : RingHom.ker (algebraMap A' B) ≤ RingHom.ker f := by
    intro a ha
    have h0 : (a : Ω) = 0 := congrArg Subtype.val (RingHom.mem_ker.1 ha)
    rw [RingHom.mem_ker, show a = 0 from Subtype.ext h0, map_zero]
  obtain ⟨g, hg⟩ := algebraMapEqF_4 (A := A') (B := B) f hRingHomEqBy_2
  have hgvImpl : ∀ (a : Ω) (ha : a ∈ A') (hb : a ∈ B), g ⟨a, hb⟩ = f ⟨a, ha⟩ :=
    fun a ha _ => RingHom.congr_fun hg ⟨a, ha⟩
  let ξ : integralClosure R Ω →+* K :=
    ρ.comp ((integralClosure R Ω).val.toRingHom.codRestrict O fun b => hRA b b.2 O hAO)
  let finiteIndexInProof : integralClosure R Ω →+* K :=
    g.comp ((integralClosure R Ω).val.toRingHom.codRestrict B fun b => hcrit b (hRA b b.2))
  have hagreeImpl : ∀ a : R, ξ (algebraMap _ _ a) = finiteIndexInProof (algebraMap _ _ a) := by
    intro a
    obtain ⟨P, hP⟩ := (hAevalEqBy _).1 a.2
    have hb : (a : Ω) ∈ B := hcrit _ fun V hV => hV _ a.2
    have h1 : ξ (algebraMap R (integralClosure R Ω) a) = ρ ⟨(a : Ω), hAO _ a.2⟩ := rfl
    have h2 : finiteIndexInProof (algebraMap R (integralClosure R Ω) a) = g ⟨(a : Ω), hb⟩ := rfl
    rw [h1, h2, hgvImpl _ (hABound_3 _ a.2), hAeval _ _ (bind₁ (fun i => (bind₁ S.F)^[l] (X i)) P)
      (by simp only [aeval_bind₁, submoduleInProof_679]; exact hP), aevalIdentity_517 O hO ρ continuousInProof_99 y hyO P _ _ hP]
    simp only [aevalInProof_88]
    rw [hζ, aeval_bind₁]
  obtain ⟨τ, hτ⟩ := D.existsIntegralClosure R ξ finiteIndexInProof hagreeImpl
  have hWittVectorIdentity_8 : ∀ r ∈ A, τ r = r := fun r hr => τ.commutes ⟨r, hr⟩
  have hAevalIdentity_136 : ∀ P : S.R, aeval (fun i => τ (w i)) P = τ (aeval w P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp only [aeval_C]; exact (hWittVectorIdentity_8 _ (A.algebraMap_mem c)).symm
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X]
  have hLogLeR : ∀ i, IsIntegral R (w i) := fun i => (isIntegralIff_12 A _).2 (hwA i)
  refine ⟨fun i => τ (w i), ?_, ?_, ?_⟩
  · intro P hP
    exact RingHom.mem_ker.2 (by rw [hAevalIdentity_136, RingHom.mem_ker.1 (hw hP), map_zero])
  · funext i
    rw [← S.aevalEqPow_12 l (fun i => τ (w i)) i, hAevalIdentity_136, S.aevalEqPow_12, hwy]
    exact hWittVectorIdentity_8 _ ((hAevalEqBy _).2 ⟨X i, aeval_X _ _⟩)
  · intro i
    have hb : IsIntegral R (τ (w i)) := (hLogLeR i).map τ
    have h5 := hτ ⟨w i, hLogLeR i⟩ ⟨τ (w i), hb⟩ rfl
    have e1 : finiteIndexInProof ⟨w i, hLogLeR i⟩ = ρ ⟨z i, hz i⟩ := by
      show g ⟨w i, _⟩ = _
      refine (hgvImpl _ ((hAevalIff_2 _).2 ⟨X i, aeval_X _ _⟩) _).trans ?_
      rw [hAeval _ _ (X i) (aeval_X _ _), hζ, aeval_X]
    have e2 : ξ ⟨τ (w i), hb⟩ = ρ ⟨τ (w i), hRA _ hb O hAO⟩ := rfl
    rw [e1, e2] at h5
    exact (hUnfoldIdentity_10 _ _ _ _).1 h5.symm

theorem intermediateFieldAdjoin_43 {F L : Type} [Field F] [Field L] [Algebra F L] {s B : Set L}
    (h : ∀ x ∈ s, IsAlgebraic (Algebra.adjoin F B) x) :
    ∀ z ∈ IntermediateField.adjoin F s, IsAlgebraic (Algebra.adjoin F B) z := by
  intro z hz
  simp only [← IntermediateField.isAlgebraic_adjoin_iff] at h ⊢
  have hle : IntermediateField.adjoin F s ≤
      (algebraicClosure (IntermediateField.adjoin F B) L).restrictScalars F := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact mem_algebraicClosure_iff.2 (h x hx)
  exact mem_algebraicClosure_iff.1 (hle hz)

theorem trdegLeCardinal_2 {F L : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L)
    {B : Set L} (hB : B ⊆ E) (h : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F B) z) :
    Algebra.trdeg F E ≤ Cardinal.mk B := by
  set B' : Set E := Subtype.val ⁻¹' B with hB'
  set A' := Algebra.adjoin F B' with hA'
  have hmapImpl : A'.map E.val = Algebra.adjoin F B := by
    rw [hA', AlgHom.map_adjoin]
    congr 1
    exact Set.image_preimage_eq_of_subset (by simpa using hB)
  let e := A'.equivMapOfInjective E.val E.val.toRingHom.injective
  let _ : Algebra (A'.map E.val) A' := e.symm.toRingHom.toAlgebra
  have : IsScalarTower (A'.map E.val) A' L := .of_algebraMap_eq fun r => by
    show (r : L) = E.val ((e.symm r : A') : E)
    conv_lhs => rw [← e.apply_symm_apply r]
    rfl
  have : Algebra.IsAlgebraic A' E := ⟨fun z => by
    rw [← isAlgebraic_algebraMap_iff (A := L) (algebraMap E L).injective]
    have hz := h z z.2
    rw [← hmapImpl] at hz
    exact hz.extendScalars e.symm.injective⟩
  calc Algebra.trdeg F E ≤ Cardinal.mk B' := Algebra.IsAlgebraic.trdeg_le_cardinalMk F B'
    _ ≤ Cardinal.mk B := Cardinal.mk_preimage_of_injective _ _ Subtype.val_injective

theorem trdegEqCardinal_4 {F L : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L)
    {B : Set L} (hB : B ⊆ E) (hi : AlgebraicIndepOn F id B)
    (h : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F B) z) : Algebra.trdeg F E = Cardinal.mk B := by
  refine le_antisymm (trdegLeCardinal_2 E hB h) ?_
  let g : B → E := fun b => ⟨b.1, hB b.2⟩
  have hg : AlgebraicIndependent F g := AlgebraicIndependent.of_comp E.val hi
  exact hg.cardinalMk_le_trdeg

theorem trdegIdentity_27 {F L : Type} [Field F] [Field L] [Algebra F L] {s s' : Set L} (hss : s ⊆ s')
    (h : ∀ x ∈ s', IsAlgebraic (Algebra.adjoin F s) x) :
    Algebra.trdeg F (IntermediateField.adjoin F s) =
      Algebra.trdeg F (IntermediateField.adjoin F s') := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid F L).exists_isBasis s (by simp)
  rw [AlgebraicIndependent.matroid_isBasis_iff] at hB
  obtain ⟨hi, hBs, halg⟩ := hB
  rw [trdegEqCardinal_4 _ (hBs.trans (IntermediateField.subset_adjoin F s)) hi (intermediateFieldAdjoin_43 halg),
    trdegEqCardinal_4 _ ((hBs.trans hss).trans (IntermediateField.subset_adjoin F s')) hi
      (intermediateFieldAdjoin_43 fun x hx => (h x hx).adjoin_of_forall_isAlgebraic fun z hz => halg z hz.1)]

theorem algebraicIndependent_27 {F L : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L)
    {m : ℕ} (hm : Algebra.trdeg F E = m) (v : Fin m → L) (hvImpl : ∀ a, v a ∈ E)
    (h : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F (Set.range v)) z) : AlgebraicIndependent F v := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid F L).exists_isBasis (Set.range v) (by simp)
  rw [AlgebraicIndependent.matroid_isBasis_iff] at hB
  obtain ⟨hi, hBs, halg⟩ := hB
  have hE : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F B) z := fun z hz =>
    (h z hz).adjoin_of_forall_isAlgebraic fun x hx => halg x hx.1
  have h1 := trdegLeCardinal_2 E (hBs.trans (Set.range_subset_iff.2 hvImpl)) hE
  rw [hm] at h1
  have hfin : (Set.range v).Finite := Set.finite_range v
  have hCardinalIdentity : B.Finite := hfin.subset hBs
  have hCBound_2 : (B.ncard : Cardinal) = Cardinal.mk B := by
    have := hCardinalIdentity.to_subtype
    rw [← Nat.card_coe_set_eq, Nat.cast_card]
  have hmBImpl : m ≤ B.ncard := by exact_mod_cast h1.trans hCBound_2.symm.le
  have hrv : (Set.range v).ncard ≤ m := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  have hOneBound_30 : B = Set.range v :=
    Set.eq_of_subset_of_ncard_le hBs (hrv.trans hmBImpl) hfin
  have hinj : Function.Injective v := by
    have hb := (Set.rangeFactorization_surjective (f := v)).bijective_of_nat_card_le
      (by rw [Nat.card_coe_set_eq, ← hOneBound_30, Nat.card_eq_fintype_card, Fintype.card_fin]; exact hmBImpl)
    intro a b hab
    exact hb.1 (Subtype.ext hab)
  rw [hOneBound_30] at hi
  exact (algebraicIndependent_subtype_range hinj).1 hi

theorem maxIdentity_259 {L ι : Type} [Field L] [Fintype ι] (O : ValuationSubring L) (w : ι → L)
    {e : ℕ} (he : 0 < e) : max 1 (valueGroupInProof O fun a => w a ^ e) = max 1 (valueGroupInProof O w) ^ e := by
  have hvImpl : valueGroupInProof O (fun a => w a ^ e) = valueGroupInProof O w ^ e := by
    apply le_antisymm
    · exact Finset.sup_le fun a _ => by
        rw [map_pow]
        exact pow_le_pow_left'
          (Finset.le_sup (f := fun i => O.valuation (w i)) (Finset.mem_univ a)) e
    · show (Finset.univ.sup fun i => O.valuation (w i)) ^ e ≤
        Finset.univ.sup fun i => O.valuation (w i ^ e)
      rcases isEmpty_or_nonempty ι with hι | hι
      · have h0 : (⊥ : O.ValueGroup) = 0 := le_antisymm bot_le zero_le
        simp [Finset.univ_eq_empty, h0, zero_pow he.ne']
      · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun i => O.valuation (w i))
        rw [ha, ← map_pow]
        exact Finset.le_sup (f := fun i => O.valuation (w i ^ e)) (Finset.mem_univ a)
  rw [hvImpl]
  rcases le_total (valueGroupInProof O w) 1 with h | h
  · rw [max_eq_left h, max_eq_left (pow_le_one' h e), one_pow]
  · rw [max_eq_right h, max_eq_right (one_le_pow_of_one_le' h e)]

theorem adjoinEqPow (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.subringInProof_3 y) {m : ℕ} (hm : algebraicIndependentEqZero Ψ (Set.range y) = m)
    (u : Fin m → Ω) (hu : ∀ a, u a ∈ S.detIdentity_2 y) (e : ℕ) (he : 0 < e) (hvImpl : ∀ O : ValuationSubring Ω, Over Ψ O →
      max 1 (valueGroupInProof O u) = max 1 (valueGroupInProof O fun i => y (.inl i)) ^ e) :
    0 < S.ringHomEqSupport Ψ y ∧ (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.detIdentity_2 y) = e ^ m * S.ringHomEqSupport Ψ y := by
  classical
  set t : Fin S.n → Ω := fun i => y (.inl i) with ht
  set E : IntermediateField Ψ Ω := IntermediateField.adjoin Ψ (Set.range y) with hBallIdentity_2
  have hAlgebraMapBound_7 : Algebra.trdeg Ψ E = m := hm
  have epInProof_3 : ∀ O : ValuationSubring Ω, Over Ψ O → Over k O := fun O hO c => by
    rw [IsScalarTower.algebraMap_apply k Ψ Ω]; exact hO _
  have hint : ∀ j, IsIntegral (Algebra.adjoin k (Set.range t)) (y (.inr j)) := by
    intro j
    obtain ⟨χ, hχ, hmem⟩ := S.integral j
    have h0 : aeval y (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 :=
      (RingHom.mem_ker).1 (h hmem)
    let φ := (aeval (fun i => (⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
      Algebra.adjoin k (Set.range t))) : MvPolynomial (Fin S.n) k →ₐ[k] _).toRingHom
    have hφ : (algebraMap (Algebra.adjoin k (Set.range t)) Ω).comp φ =
        (aeval (R := k) y).toRingHom.comp (rename Sum.inl : _ →ₐ[k] _).toRingHom := by
      apply MvPolynomial.ringHom_ext <;> intro <;> simp [φ, t]
    refine ⟨χ.map φ, hχ.map _, ?_⟩
    have hy : y (.inr j) = (aeval (R := k) y).toRingHom (X (Sum.inr j)) := by simp
    rw [Polynomial.eval₂_map, hφ, hy, ← Polynomial.hom_eval₂]
    exact h0
  have hCircleMapDistinct : ∀ O : ValuationSubring Ω, Over k O → (∀ i, t i ∈ O) → ∀ i, y i ∈ O := by
    intro O hO ht' i
    cases i with
    | inl i => exact ht' i
    | inr j =>
      refine (D.isIntegralIffMonic (Algebra.adjoin k (Set.range t)) (y (.inr j))).1 (hint j) O
        fun a ha => ?_
      let A : Subalgebra k Ω := { O.toSubring with algebraMap_mem' := hO }
      exact (Algebra.adjoin_le (S := A) (by rintro _ ⟨i, rfl⟩; exact ht' i)) ha
  have hIsIntegralIdentity_2 : ∀ {ι' : Type} [Fintype ι'] (w : ι' → Ω),
      (∀ O : ValuationSubring Ω, Over Ψ O → valueGroupInProof O t ≤ max 1 (valueGroupInProof O w)) →
      ∀ i, IsIntegral (Algebra.adjoin Ψ (Set.range w)) (y i) := by
    intro ι' _ w hw i
    rw [D.isIntegralIffMonic]
    intro O hO
    have hOverEqSubalgebra : Over Ψ O := fun c => hO _ (Subalgebra.algebraMap_mem _ c)
    have hw1 : valueGroupInProof O w ≤ 1 := Finset.sup_le fun a _ =>
      (O.valuation_le_one_iff _).2 (hO _ (Algebra.subset_adjoin ⟨a, rfl⟩))
    have ht1Impl : ∀ i, t i ∈ O := fun i => (O.valuation_le_one_iff _).1 <|
      (Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i)).trans
        ((hw O hOverEqSubalgebra).trans (max_le le_rfl hw1))
    exact hCircleMapDistinct O (epInProof_3 O hOverEqSubalgebra) ht1Impl i
  have hIsAlgebraicIdentity_7 : ∀ {ι' : Type} [Fintype ι'] (w : ι' → Ω),
      (∀ O : ValuationSubring Ω, Over Ψ O → valueGroupInProof O t ≤ max 1 (valueGroupInProof O w)) →
      ∀ z ∈ E, IsAlgebraic (Algebra.adjoin Ψ (Set.range w)) z := fun w hw =>
    intermediateFieldAdjoin_43 (by rintro _ ⟨i, rfl⟩; exact (hIsIntegralIdentity_2 w hw i).isAlgebraic)
  have hindep : ∀ w : Fin m → Ω, (∀ a, w a ∈ E) →
      (∀ O : ValuationSubring Ω, Over Ψ O → valueGroupInProof O t ≤ max 1 (valueGroupInProof O w)) →
      AlgebraicIndependent Ψ w := fun w hwE hw => algebraicIndependent_27 E hAlgebraMapBound_7 w hwE (hIsAlgebraicIdentity_7 w hw)
  have hpos : ∀ w : Fin m → Ω, (∀ a, w a ∈ E) →
      (∀ O : ValuationSubring Ω, Over Ψ O → valueGroupInProof O t ≤ max 1 (valueGroupInProof O w)) →
      0 < (IntermediateField.adjoin Ψ (Set.range w)).relfinrank E := by
    intro w hwE hw
    have hle : IntermediateField.adjoin Ψ (Set.range w) ≤ E :=
      IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hwE)
    rw [IntermediateField.relfinrank_eq_finrank_of_le hle, IntermediateField.extendScalars_adjoin]
    have : FiniteDimensional (IntermediateField.adjoin Ψ (Set.range w))
        (IntermediateField.adjoin (IntermediateField.adjoin Ψ (Set.range w)) (Set.range y)) :=
      IntermediateField.finiteDimensional_adjoin fun x hx => by
        obtain ⟨i, rfl⟩ := hx
        exact (IntermediateField.isAlgebraic_adjoin_iff.2 (hIsIntegralIdentity_2 w hw i).isAlgebraic).isIntegral
    exact Module.finrank_pos
  have hmt : algebraicIndependentEqZero Ψ (Set.range t) = m := by
    show Algebra.trdeg Ψ (IntermediateField.adjoin Ψ (Set.range t)) = m
    rw [trdegIdentity_27 (s' := Set.range y) (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩)
      (by rintro _ ⟨i, rfl⟩; exact (hIsIntegralIdentity_2 t (fun O _ => le_max_right _ _) i).isAlgebraic)]
    exact hm
  obtain ⟨u₀, hMinimalPeriod_16, hMinimalPeriod_19⟩ := D.valueGroupLeMax Ψ t hmt
  have hIdealEqBy_11 : ∀ x ∈ Submodule.span k (Set.range t), x ∈ E := fun x hx =>
    (Submodule.span_le (p := (E.restrictScalars k).toSubalgebra.toSubmodule)).2
      (by rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin Ψ _ ⟨.inl i, rfl⟩) hx
  have hValuationSubringOver : ∀ O : ValuationSubring Ω, Over k O → ∀ x ∈ Submodule.span k (Set.range t),
      O.valuation x ≤ valueGroupInProof O t := by
    intro O hO x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i)
    | zero => simp
    | add x z _ _ hx hz => exact (Valuation.map_add _ _ _).trans (max_le hx hz)
    | smul a x _ hx =>
      rw [Algebra.smul_def, Valuation.map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO a))).trans hx
  have hDetIdentity_25 : ∀ x ∈ S.detIdentity_2 y, x ∈ E := fun x hx =>
    (IntermediateField.adjoin_le_iff.2
      (fun z hz => (IntermediateField.subset_adjoin Ψ _ hz : z ∈ E)) :
      S.detIdentity_2 y ≤ E.restrictScalars k) hx
  have hMinimalPeriod : ∀ a, u₀ a ∈ E := fun a => hIdealEqBy_11 _ (hMinimalPeriod_16 a)
  have hMaxIdentity_35 : ∀ O : ValuationSubring Ω, Over Ψ O → max 1 (valueGroupInProof O u₀) = max 1 (valueGroupInProof O t) :=
    fun O hO => le_antisymm
      (max_le_max le_rfl (Finset.sup_le fun a _ => hValuationSubringOver O (epInProof_3 O hO) _ (hMinimalPeriod_16 a)))
      (max_le (le_max_left _ _) (hMinimalPeriod_19 O hO))
  have hmuImpl : ∀ O : ValuationSubring Ω, Over Ψ O →
      max 1 (valueGroupInProof O u) = max 1 (valueGroupInProof O fun a => u₀ a ^ e) := fun O hO => by
    rw [hvImpl O hO, maxIdentity_259 O u₀ he, hMaxIdentity_35 O hO]
  have hValuationSubringOver_2 : ∀ O : ValuationSubring Ω, Over Ψ O →
      valueGroupInProof O t ≤ max 1 (valueGroupInProof O fun a => u₀ a ^ e) := fun O hO => by
    rw [maxIdentity_259 O u₀ he, hMaxIdentity_35 O hO]
    exact (le_max_right _ _).trans (le_self_pow (le_max_left _ _) he.ne')
  have hHindepIdentity := hindep u₀ hMinimalPeriod hMinimalPeriod_19
  have hPowEqPowMem : ∀ a, u₀ a ^ e ∈ E := fun a => pow_mem (hMinimalPeriod a) e
  have hHindepIdentity_2 := hindep _ hPowEqPowMem hValuationSubringOver_2
  have algebraMapRatFunc_6 : ∀ a, u a ∈ E := fun a => hDetIdentity_25 _ (hu a)
  have hMaxIdentity_38 : ∀ O : ValuationSubring Ω, Over Ψ O → valueGroupInProof O t ≤ max 1 (valueGroupInProof O u) :=
    fun O hO => by rw [hmuImpl O hO]; exact hValuationSubringOver_2 O hO
  have hui := hindep u algebraMapRatFunc_6 hMaxIdentity_38
  have h1 := D.finrankPos u (fun a => u₀ a ^ e) hui E algebraMapRatFunc_6 hPowEqPowMem (hpos u algebraMapRatFunc_6 hMaxIdentity_38)
    (fun O hO => (le_max_right _ _).trans (hmuImpl O hO).ge)
  have h2 := D.finrankPos (fun a => u₀ a ^ e) u hHindepIdentity_2 E hPowEqPowMem algebraMapRatFunc_6 (hpos _ hPowEqPowMem hValuationSubringOver_2)
    (fun O hO => (le_max_right _ _).trans (hmuImpl O hO).le)
  have hpowImpl := D.adjoinEqPow_3 u₀ hHindepIdentity he
  have hle1 : IntermediateField.adjoin Ψ (Set.range fun a => u₀ a ^ e) ≤
      IntermediateField.adjoin Ψ (Set.range u₀) :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨a, rfl⟩; exact pow_mem (IntermediateField.subset_adjoin Ψ (Set.range u₀) ⟨a, rfl⟩ :
        u₀ a ∈ IntermediateField.adjoin Ψ (Set.range u₀)) e)
  have hle2 : IntermediateField.adjoin Ψ (Set.range u₀) ≤ E :=
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hMinimalPeriod)
  have htower := IntermediateField.relfinrank_mul_relfinrank hle1 hle2
  have hconv : ∀ w : Fin m → Ω, (Ψ ⊔ adjoin k (Set.range w)).relfinrank (Ψ ⊔ S.detIdentity_2 y) =
      (IntermediateField.adjoin Ψ (Set.range w)).relfinrank E := by
    intro w
    rw [TwoLeIdealMvPolynomialTrdegData.detIdentity_2, ← IntermediateField.restrictScalars_adjoin_eq_sup,
      ← IntermediateField.restrictScalars_adjoin_eq_sup]
    rfl
  have torsionPoints : S.ringHomEqSupport Ψ y = (IntermediateField.adjoin Ψ (Set.range u₀)).relfinrank E := by
    unfold TwoLeIdealMvPolynomialTrdegData.ringHomEqSupport
    apply IsGreatest.csSup_eq
    refine ⟨⟨m, u₀, hm, hMinimalPeriod_16, (hconv u₀).symm⟩, ?_⟩
    rintro N ⟨m', u', hm', hu', rfl⟩
    obtain rfl : m' = m := by exact_mod_cast hm'.symm.trans hm
    rw [hconv]
    exact D.finrankPos u₀ u' hHindepIdentity E hMinimalPeriod (fun a => hIdealEqBy_11 _ (hu' a)) (hpos u₀ hMinimalPeriod hMinimalPeriod_19)
      (fun O hO => (Finset.sup_le fun a _ => hValuationSubringOver O (epInProof_3 O hO) _ (hu' a)).trans (hMinimalPeriod_19 O hO))
  refine ⟨?_, ?_⟩
  · rw [torsionPoints]; exact hpos u₀ hMinimalPeriod hMinimalPeriod_19
  · rw [hconv, torsionPoints, le_antisymm h2 h1, ← htower, hpowImpl]
theorem rangeEqM_3 (Ψ : IntermediateField k Ω) (y : S.ι → Ω) : ∃ m : ℕ, algebraicIndependentEqZero Ψ (Set.range y) = m := by
  classical
  have : Algebra.EssFiniteType Ψ (adjoin Ψ (Set.range y)) :=
    IntermediateField.essFiniteType_iff.mpr ⟨(Set.range y).toFinset, by simp⟩
  exact Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 _ _)

theorem isIntegralGtInl_2 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.subringInProof_3 y) (i : S.ι) :
    IsIntegral (adjoin Ψ (Set.range fun j => y (.inl j))) (y i) := by
  set E₀ := adjoin Ψ (Set.range fun j => y (.inl j))
  have hmem : ∀ j, y (.inl j) ∈ E₀ := fun j => subset_adjoin _ _ ⟨j, rfl⟩
  rcases i with i | j
  · exact isIntegral_algebraMap (R := E₀) (A := Ω) (x := ⟨_, hmem i⟩)
  · obtain ⟨χ, hχ, hI⟩ := S.integral j
    have h1 := RingHom.mem_ker.mp (h hI)
    let φ : MvPolynomial (Fin S.n) k →+* E₀ :=
      eval₂Hom ((algebraMap Ψ E₀).comp (algebraMap k Ψ)) fun j => ⟨_, hmem j⟩
    refine ⟨χ.map φ, hχ.map φ, ?_⟩
    have hφ : (algebraMap E₀ Ω).comp φ =
        (aeval y).toRingHom.comp (rename Sum.inl : _ →ₐ[k] S.R).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
      · simp only [φ, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, rename_C, aeval_C]
        rw [← IsScalarTower.algebraMap_apply Ψ E₀ Ω, ← IsScalarTower.algebraMap_apply k Ψ Ω]
      · simp [φ]
    have hy : y (.inr j) = (aeval y : S.R →ₐ[k] Ω).toRingHom (X (.inr j)) := by simp
    rw [Polynomial.eval₂_map, hφ, hy, ← Polynomial.hom_eval₂]
    exact h1

theorem rangeIdentity_298 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.subringInProof_3 y) :
    algebraicIndependentEqZero Ψ (Set.range y) = algebraicIndependentEqZero Ψ (Set.range fun i => y (.inl i)) := by
  set E₀ := adjoin Ψ (Set.range fun j => y (.inl j))
  set E' : IntermediateField E₀ Ω := adjoin E₀ (Set.range y)
  have hE : E'.restrictScalars Ψ = adjoin Ψ (Set.range y) := by
    rw [adjoin_adjoin_left]
    congr 1
    exact Set.union_eq_right.mpr (Set.range_comp_subset_range Sum.inl y)
  have : Algebra.IsAlgebraic E₀ E' := by
    refine isAlgebraic_adjoin fun x hx => ?_
    obtain ⟨i, rfl⟩ := hx
    exact S.isIntegralGtInl_2 Ψ h i
  have : FaithfulSMul Ψ E₀ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap Ψ E₀).injective
  have : FaithfulSMul E₀ E' :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap E₀ E').injective
  have h0 := trdeg_add_eq Ψ E₀ (A := E')
  rw [trdeg_eq_zero (R := E₀) (A := E'), add_zero] at h0
  unfold algebraicIndependentEqZero
  rw [← hE]
  exact h0.symm

theorem valuationLeMax_5 (Ψ : IntermediateField k Ω) (y : S.ι → Ω) (O : ValuationSubring Ω)
    (hO : Over Ψ O) {x : Ω} (hx : x ∈ Submodule.span k (Set.range fun i => y (.inl i))) :
    O.valuation x ≤ max 1 (valueGroupInProof O fun i => y (.inl i)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact le_max_of_le_right
      (Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ i))
  | zero => simp
  | add x z _ _ hx hz => exact (Valuation.map_add _ _ _).trans (max_le hx hz)
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    have hc : O.valuation (algebraMap k Ω c) ≤ 1 := by
      rw [O.valuation_le_one_iff, IsScalarTower.algebraMap_apply k Ψ Ω]
      exact hO _
    exact (mul_le_of_le_one_left' hc).trans hx

theorem valuePos_188 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.subringInProof_3 y) : 0 < S.ringHomEqSupport Ψ y := by
  obtain ⟨m, hm⟩ := S.rangeEqM_3 Ψ y
  obtain ⟨u, hu, hvImpl⟩ := ValuationHeightToolkit.D.valueGroupLeMax Ψ (fun i : Fin S.n => y (.inl i))
    ((S.rangeIdentity_298 Ψ h).symm.trans hm)
  refine (S.adjoinEqPow Ψ h hm u (fun a => ?_) 1 one_pos (fun O hO => ?_)).1
  · refine Submodule.span_le (p := (S.detIdentity_2 y).toSubalgebra.toSubmodule).mpr ?_ (hu a)
    rintro _ ⟨i, rfl⟩
    exact subset_adjoin _ _ ⟨_, rfl⟩
  · rw [pow_one]
    apply le_antisymm
    · exact max_le le_sup_left (Finset.sup_le fun a _ => S.valuationLeMax_5 Ψ y O hO (hu a))
    · exact max_le le_sup_left (hvImpl O hO)
theorem trdegBound_17 {R R' A A' : Type} [Field R] [Field R'] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R' A'] (f : R →+* R') (g : A →+* A') (hf : Function.Surjective f)
    (hg : Function.Injective g) (h : ∀ r, algebraMap R' A' (f r) = g (algebraMap R A r)) :
    Algebra.trdeg R A ≤ Algebra.trdeg R' A' := by
  rw [Algebra.trdeg]
  exact ciSup_le' fun i ↦
    (i.2.ringHom_of_comp_eq f g hf hg (RingHom.ext fun r ↦ h r)).cardinalMk_le_trdeg
theorem trdegBound_23 {R R' A A' : Type} [Field R] [Field R'] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R' A'] (f : R →+* R') (g : A →+* A') (hf : Function.Injective f)
    (hg : Function.Surjective g) (h : ∀ r, algebraMap R' A' (f r) = g (algebraMap R A r)) :
    Algebra.trdeg R' A' ≤ Algebra.trdeg R A := by
  rw [Algebra.trdeg]
  refine ciSup_le' fun i ↦ ?_
  have hx : AlgebraicIndependent R (fun a : i.1 ↦ Function.invFun g (a : A')) := by
    refine AlgebraicIndependent.of_ringHom_of_comp_eq f g ?_ hf (RingHom.ext fun r ↦ h r)
    convert i.2 using 1
    funext a
    exact Function.invFun_eq (hg a)
  exact hx.cardinalMk_le_trdeg
theorem adjoinIdentity_25 {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω')
    (Ψ : IntermediateField k Ω) (s : Set Ω) :
    ((adjoin Ψ s).restrictScalars k).map φ = (adjoin (Ψ.map φ) (φ '' s)).restrictScalars k := by
  rw [restrictScalars_adjoin, restrictScalars_adjoin, adjoin_map, Set.image_union, coe_map]
theorem injectiveInjectiveEq {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω')
    (Ψ : IntermediateField k Ω) (s : Set Ω) : algebraicIndependentEqZero (Ψ.map φ) (φ '' s) = algebraicIndependentEqZero Ψ s := by
  have hinj : Function.Injective φ := (φ : Ω →+* Ω').injective
  have hmem : ∀ x : Ω, x ∈ adjoin Ψ s → φ x ∈ adjoin (Ψ.map φ) (φ '' s) := fun x hx ↦ by
    have : φ x ∈ ((adjoin Ψ s).restrictScalars k).map φ :=
      (IntermediateField.mem_map _).mpr ⟨x, hx, rfl⟩
    rwa [adjoinIdentity_25] at this
  let f : Ψ →+* Ψ.map φ :=
    { toFun := fun r ↦ ⟨φ r, (IntermediateField.mem_map _).mpr ⟨r, r.2, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := fun a b ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b ↦ by ext; simp }
  let g : adjoin Ψ s →+* adjoin (Ψ.map φ) (φ '' s) :=
    { toFun := fun x ↦ ⟨φ x, hmem x x.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b ↦ by ext; simp }
  have hf : Function.Injective f := fun a b hab ↦ Subtype.ext (hinj (congrArg Subtype.val hab))
  have hf' : Function.Surjective f := fun b ↦ by
    obtain ⟨x, hx, hxb⟩ := (IntermediateField.mem_map _).mp b.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxb⟩
  have hg : Function.Injective g := fun a b hab ↦ Subtype.ext (hinj (congrArg Subtype.val hab))
  have hg' : Function.Surjective g := fun b ↦ by
    have hb : (b : Ω') ∈ ((adjoin Ψ s).restrictScalars k).map φ := by
      rw [adjoinIdentity_25]; exact b.2
    obtain ⟨x, hx, hxb⟩ := (IntermediateField.mem_map _).mp hb
    exact ⟨⟨x, hx⟩, Subtype.ext hxb⟩
  have h : ∀ r, algebraMap (Ψ.map φ) (adjoin (Ψ.map φ) (φ '' s)) (f r) =
      g (algebraMap Ψ (adjoin Ψ s) r) := fun r ↦ Subtype.ext rfl
  exact le_antisymm (trdegBound_23 f g hf hg' h) (trdegBound_17 f g hf' hg h)
theorem mapMatrixIdentity_11 {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω') (Ψ : IntermediateField k Ω) (y : S.ι → Ω) :
    S.ringHomEqSupport (Ψ.map φ) (φ ∘ y) = S.ringHomEqSupport Ψ y := by
  have minpolyInProof_5 : S.detIdentity_2 (φ ∘ y) = (S.detIdentity_2 y).map φ := by
    unfold TwoLeIdealMvPolynomialTrdegData.detIdentity_2; rw [adjoin_map, Set.range_comp]
  have hsup : ∀ {m : ℕ} (v : Fin m → Ω),
      Ψ.map φ ⊔ adjoin k (Set.range (φ ∘ v)) = (Ψ ⊔ adjoin k (Set.range v)).map φ := by
    intro m v; rw [IntermediateField.map_sup, adjoin_map, Set.range_comp]
  have htrImpl : algebraicIndependentEqZero (Ψ.map φ) (Set.range (φ ∘ y)) = algebraicIndependentEqZero Ψ (Set.range y) := by
    rw [Set.range_comp]; exact injectiveInjectiveEq φ Ψ _
  have hspanImpl : Submodule.span k (Set.range fun i ↦ (φ ∘ y) (.inl i)) =
      (Submodule.span k (Set.range fun i ↦ y (.inl i))).map φ.toLinearMap := by
    rw [← Submodule.span_image]
    congr 1
    ext x
    simp
  unfold TwoLeIdealMvPolynomialTrdegData.ringHomEqSupport
  congr 1
  ext N
  constructor
  · rintro ⟨m, u, hm, hu, rfl⟩
    have hex : ∀ a, ∃ v, v ∈ Submodule.span k (Set.range fun i ↦ y (.inl i)) ∧
        φ.toLinearMap v = u a := fun a ↦ by
      have := hu a
      rw [hspanImpl] at this
      exact Submodule.mem_map.mp this
    choose v hvImpl hvu using hex
    obtain rfl : u = φ ∘ v := funext fun a ↦ by simpa using (hvu a).symm
    refine ⟨m, v, by rw [← htrImpl]; exact hm, hvImpl, ?_⟩
    rw [hsup, minpolyInProof_5, ← IntermediateField.map_sup, relfinrank_map_map]
  · rintro ⟨m, v, hm, hvImpl, rfl⟩
    refine ⟨m, φ ∘ v, htrImpl.trans hm, fun a ↦ ?_, ?_⟩
    · rw [hspanImpl]; exact Submodule.mem_map_of_mem (hvImpl a)
    · rw [hsup, minpolyInProof_5, ← IntermediateField.map_sup, relfinrank_map_map]
theorem intermediateFieldIdentity_64 {Ω' : Type} [Field Ω'] [Algebra k Ω'] {y : S.ι → Ω} {y' : S.ι → Ω'}
    (h : colLeSpan k y = colLeSpan k y') : ∃ φ : IntermediateField.adjoin k (Set.range y) →ₐ[k] Ω',
      ∀ i, φ ⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ = y' i := by
  classical
  let f := (aeval y : S.R →ₐ[k] Ω).rangeRestrict
  have hf : Function.Surjective f := AlgHom.rangeRestrict_surjective _
  let e := Ideal.quotientKerAlgEquivOfSurjective hf
  have hkerImpl : RingHom.ker f = colLeSpan k y := AlgHom.ker_rangeRestrict _
  let g₀ : S.R ⧸ RingHom.ker f →ₐ[k] Ω' := Ideal.Quotient.liftₐ (RingHom.ker f) (aeval y') (by
    intro a ha
    rw [hkerImpl, h] at ha
    exact RingHom.mem_ker.mp ha)
  have hg₀ : Function.Injective g₀ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem, hkerImpl, h]
    simp only [g₀, Ideal.Quotient.liftₐ_apply] at hq
    exact RingHom.mem_ker.mpr hq
  have heq := Algebra.adjoin_range_eq_range_aeval k y
  let g : Algebra.adjoin k (Set.range y) →ₐ[k] Ω' :=
    (g₀.comp e.symm.toAlgHom).comp (Subalgebra.equivOfEq _ _ heq).toAlgHom
  have hg : Function.Injective g :=
    hg₀.comp (e.symm.injective.comp (Subalgebra.equivOfEq _ _ heq).injective)
  open IntermediateField.algebraAdjoinAdjoin in
  refine ⟨IsFractionRing.liftAlgHom (K := IntermediateField.adjoin k (Set.range y)) hg, fun i => ?_⟩
  have hmem : y i ∈ Algebra.adjoin k (Set.range y) := Algebra.subset_adjoin ⟨i, rfl⟩
  have hx : (⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ :
      IntermediateField.adjoin k (Set.range y)) =
      algebraMap (Algebra.adjoin k (Set.range y)) (IntermediateField.adjoin k (Set.range y))
        ⟨y i, hmem⟩ := rfl
  rw [hx, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  have he : e.symm (Subalgebra.equivOfEq _ _ heq ⟨y i, hmem⟩) = Ideal.Quotient.mk _ (X i) := by
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    simp [e, f]
  show g₀ (e.symm (Subalgebra.equivOfEq _ _ heq ⟨y i, hmem⟩)) = y' i
  rw [he]
  exact (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _ _)
theorem botIdentity_7 {Ω' : Type} [Field Ω'] [Algebra k Ω'] {y : S.ι → Ω} {y' : S.ι → Ω'} (h : colLeSpan k y = colLeSpan k y') :
    S.ringHomEqSupport ⊥ y = S.ringHomEqSupport ⊥ y' := by
  obtain ⟨φ, hφ⟩ := S.intermediateFieldIdentity_64 h
  let L := IntermediateField.adjoin k (Set.range y)
  let y₀ : S.ι → L := fun i => ⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have h1 := S.mapMatrixIdentity_11 L.val ⊥ y₀
  have h2 := S.mapMatrixIdentity_11 φ ⊥ y₀
  rw [IntermediateField.map_bot] at h1 h2
  have e1 : (L.val ∘ y₀) = y := rfl
  have e2 : (φ ∘ y₀) = y' := funext hφ
  rw [e1] at h1
  rw [e2] at h2
  exact h1.trans h2.symm
theorem valuationLeMax_9 (O : ValuationSubring Ω) (hO : Over k O) {ι : Type} [Fintype ι] (t : ι → Ω)
    {x : Ω} (hx : x ∈ Submodule.span k (Set.range t)) : O.valuation x ≤ max 1 (valueGroupInProof O t) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i))
  | zero => rw [map_zero]; exact zero_le
  | add x y _ _ hx hy => exact (Valuation.map_add _ _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hO c⟩)).trans hx

theorem xMemAdjoin_6 (Ψ : IntermediateField k Ω) {s : Set Ω} {x : Ω} (hx : x ∈ adjoin k s) :
    x ∈ adjoin Ψ s :=
  (adjoin_le_iff.mpr (subset_adjoin Ψ s) : adjoin k s ≤ (adjoin Ψ s).restrictScalars k) hx

theorem isIntegralAdjoin_42 (Ψ : IntermediateField k Ω) {A : Subalgebra k Ω} {s : Set Ω}
    (hA : ∀ a ∈ A, a ∈ adjoin Ψ s) {x : Ω} (hx : IsIntegral A x) : IsIntegral (adjoin Ψ s) x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let φ : A →+* adjoin Ψ s :=
    { toFun := fun a => ⟨a, hA a a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨p.map φ, hp.map φ, ?_⟩
  have e : (algebraMap (adjoin Ψ s) Ω).comp φ = algebraMap A Ω := RingHom.ext fun _ => rfl
  rw [Polynomial.eval₂_map, e]
  exact hpx

theorem trdegAdjoinEq (Ψ : IntermediateField k Ω) {s t : Set Ω} (h₁ : s ⊆ adjoin Ψ t)
    (h₂ : ∀ x ∈ t, IsIntegral (adjoin Ψ s) x) : algebraicIndependentEqZero Ψ s = algebraicIndependentEqZero Ψ t := by
  show Algebra.trdeg Ψ (adjoin Ψ s) = Algebra.trdeg Ψ (adjoin Ψ t)
  have hle : adjoin Ψ s ≤ adjoin Ψ t := adjoin_le_iff.mpr h₁
  let _ : Algebra (adjoin Ψ s) (adjoin Ψ t) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower Ψ (adjoin Ψ s) (adjoin Ψ t) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (adjoin Ψ s) (adjoin Ψ t) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hc : adjoin Ψ t ≤ (algebraicClosure (adjoin Ψ s) Ω).restrictScalars Ψ :=
    adjoin_le_iff.mpr fun x hx => mem_algebraicClosure_iff.mpr (h₂ x hx).isAlgebraic
  have : Algebra.IsAlgebraic (adjoin Ψ s) (adjoin Ψ t) := by
    constructor
    intro z
    rw [← isAlgebraic_algebraMap_iff (FaithfulSMul.algebraMap_injective (adjoin Ψ t) Ω)]
    exact mem_algebraicClosure_iff.mp (hc z.2)
  have : FaithfulSMul Ψ (adjoin Ψ s) :=
    (faithfulSMul_iff_algebraMap_injective (R := Ψ) (A := adjoin Ψ s)).mpr
      (algebraMap Ψ (adjoin Ψ s)).injective
  have : FaithfulSMul (adjoin Ψ s) (adjoin Ψ t) :=
    (faithfulSMul_iff_algebraMap_injective (R := adjoin Ψ s) (A := adjoin Ψ t)).mpr
      (algebraMap (adjoin Ψ s) (adjoin Ψ t)).injective
  have h0 : Algebra.trdeg (adjoin Ψ s) (adjoin Ψ t) = 0 := trdeg_eq_zero
  rw [← trdeg_add_eq Ψ (adjoin Ψ s) (A := adjoin Ψ t), h0, add_zero]

theorem isIntegralGtInl_4 {z : S.ι → Ω} (hz : S.subringInProof_3 z) (j : Fin S.M) :
    IsIntegral (Algebra.adjoin k (Set.range fun i => z (.inl i))) (z (.inr j)) := by
  obtain ⟨χ, hχ, hI⟩ := S.integral j
  let φ : MvPolynomial (Fin S.n) k →ₐ[k] Algebra.adjoin k (Set.range fun i => z (.inl i)) :=
    aeval fun i => ⟨z (.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨χ.map φ.toRingHom, hχ.map _, ?_⟩
  have h0 : (aeval z : S.R →ₐ[k] Ω).toRingHom
      (χ.eval₂ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom (X (Sum.inr j))) = 0 :=
    RingHom.mem_ker.mp (hz hI)
  rw [Polynomial.hom_eval₂] at h0
  rw [Polynomial.eval₂_map]
  convert h0 using 2
  · refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_) <;> simp [φ]
  · simp

theorem detIdentityEqPow_2 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.subringInProof_3 y) {m : ℕ} (hm : algebraicIndependentEqZero Ψ (Set.range y) = m) :
    (Ψ ⊔ S.detIdentity_2 (S.eNNRealIdentity y)).relfinrank (Ψ ⊔ S.detIdentity_2 y) * S.ringHomEqSupport Ψ (S.eNNRealIdentity y) = S.d ^ m * S.ringHomEqSupport Ψ y := by
  have hz : S.subringInProof_3 (S.eNNRealIdentity y) := TwoLeIdealMvPolynomialTrdegData.subringInProof_3.eNNRealIdentity h
  have minpolyInProof_5 : S.detIdentity_2 (S.eNNRealIdentity y) ≤ S.detIdentity_2 y := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    refine algebra_adjoin_le_adjoin k _ ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨S.F i, rfl⟩
  have hm1 : algebraicIndependentEqZero Ψ (Set.range (S.eNNRealIdentity y)) = m := by
    refine (trdegAdjoinEq Ψ ?_ ?_).trans hm
    · rintro _ ⟨i, rfl⟩
      exact xMemAdjoin_6 Ψ (minpolyInProof_5 (subset_adjoin k _ ⟨i, rfl⟩))
    · rintro _ ⟨i, rfl⟩
      exact isIntegralAdjoin_42 Ψ (fun a ha => xMemAdjoin_6 Ψ (algebra_adjoin_le_adjoin k _ ha))
        (S.isIntegralAdjoin_6 h i)
  have hm2Impl : algebraicIndependentEqZero Ψ (Set.range fun i => S.eNNRealIdentity y (.inl i)) = m := by
    refine (trdegAdjoinEq Ψ ?_ ?_).trans hm1
    · rintro _ ⟨i, rfl⟩
      exact subset_adjoin Ψ _ ⟨.inl i, rfl⟩
    · rintro _ ⟨j, rfl⟩
      cases j with
      | inl i =>
        have hmem : S.eNNRealIdentity y (.inl i) ∈ adjoin Ψ (Set.range fun i => S.eNNRealIdentity y (.inl i)) :=
          subset_adjoin Ψ _ ⟨i, rfl⟩
        exact isIntegral_algebraMap (A := Ω)
          (x := (⟨_, hmem⟩ : adjoin Ψ (Set.range fun i => S.eNNRealIdentity y (.inl i))))
      | inr j =>
        exact isIntegralAdjoin_42 Ψ (fun a ha => xMemAdjoin_6 Ψ (algebra_adjoin_le_adjoin k _ ha))
          (S.isIntegralGtInl_4 hz j)
  obtain ⟨u, hu, hvImpl⟩ := ValuationHeightToolkit.D.valueGroupLeMax Ψ (fun i => S.eNNRealIdentity y (.inl i)) hm2Impl
  have hv' : ∀ O : ValuationSubring Ω, Over Ψ O →
      max 1 (valueGroupInProof O u) = max 1 (valueGroupInProof O fun i => S.eNNRealIdentity y (.inl i)) := by
    intro O hO
    have epInProof_3 : Over k O := fun c => by
      have := hO (algebraMap k Ψ c)
      rwa [← IsScalarTower.algebraMap_apply] at this
    refine le_antisymm (max_le (le_max_left _ _) ?_) (max_le (le_max_left _ _) (hvImpl O hO))
    exact Finset.sup_le (f := fun a => O.valuation (u a)) fun a _ => valuationLeMax_9 O epInProof_3 _ (hu a)
  have hu1 : ∀ a, u a ∈ S.detIdentity_2 (S.eNNRealIdentity y) := by
    intro a
    have hs : Submodule.span k (Set.range fun i => S.eNNRealIdentity y (.inl i)) ≤
        (S.detIdentity_2 (S.eNNRealIdentity y)).toSubalgebra.toSubmodule := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact subset_adjoin k _ ⟨.inl i, rfl⟩
    exact hs (hu a)
  obtain ⟨-, h1⟩ := S.adjoinEqPow Ψ hz hm1 u hu1 1 one_pos fun O hO => by rw [pow_one]; exact hv' O hO
  obtain ⟨-, h2⟩ := S.adjoinEqPow Ψ h hm u (fun a => minpolyInProof_5 (hu1 a)) S.d (by have := S.two_le; omega)
    fun O hO => by
      have epInProof_3 : Over k O := fun c => by
        have := hO (algebraMap k Ψ c)
        rwa [← IsScalarTower.algebraMap_apply] at this
      rw [hv' O hO]
      exact S.pole Ω y O epInProof_3 h
  rw [one_pow, one_mul] at h1
  have hle1 : Ψ ⊔ adjoin k (Set.range u) ≤ Ψ ⊔ S.detIdentity_2 (S.eNNRealIdentity y) :=
    sup_le_sup_left (adjoin_le_iff.mpr (Set.range_subset_iff.mpr hu1)) _
  have hle2 : Ψ ⊔ S.detIdentity_2 (S.eNNRealIdentity y) ≤ Ψ ⊔ S.detIdentity_2 y := sup_le_sup_left minpolyInProof_5 _
  rw [← h1, ← h2, ← IntermediateField.relfinrank_mul_relfinrank hle1 hle2]
  exact mul_comm _ _
theorem adjoinBound (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.subringInProof_3 y) {m : ℕ} (hm : algebraicIndependentEqZero Ψ (Set.range y) = m)
    (u : Fin m → Ω) (hu : ∀ a, u a ∈ Submodule.span k (Set.range fun i => y (.inl i))) :
    (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.detIdentity_2 y) ≤ S.ringHomEqSupport Ψ y := by
  have hpos := S.valuePos_188 Ψ h
  by_cases hb : BddAbove {N | ∃ (m : ℕ) (u : Fin m → Ω), algebraicIndependentEqZero Ψ (Set.range y) = m ∧
      (∀ a, u a ∈ Submodule.span k (Set.range fun i => y (.inl i))) ∧
        N = (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.detIdentity_2 y)}
  · exact le_csSup hb ⟨m, u, hm, hu, rfl⟩
  · exfalso
    have h0 : S.ringHomEqSupport Ψ y = 0 := Nat.sSup_of_not_bddAbove hb
    omega
theorem intermediateFieldIdentity_53 (s : Set Ω) : algebraicIndependentEqZero (⊥ : IntermediateField k Ω) s = algebraicIndependentEqZero k s := by
  unfold algebraicIndependentEqZero
  have : FaithfulSMul (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (algebraMap (⊥ : IntermediateField k Ω)
        (adjoin (⊥ : IntermediateField k Ω) s)).injective
  have : FaithfulSMul k (⊥ : IntermediateField k Ω) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (algebraMap k (⊥ : IntermediateField k Ω)).injective
  have h1 := trdeg_add_eq k (⊥ : IntermediateField k Ω)
    (A := adjoin (⊥ : IntermediateField k Ω) s)
  rw [trdeg_eq_zero, zero_add] at h1
  rw [h1]
  have h2 : (adjoin (⊥ : IntermediateField k Ω) s).restrictScalars k = adjoin k s := by
    rw [restrictScalars_adjoin]
    refine le_antisymm (adjoin_le_iff.2 (Set.union_subset ?_ (subset_adjoin k s)))
      (adjoin.mono _ _ _ Set.subset_union_right)
    exact fun x hx => (bot_le : ⊥ ≤ adjoin k s) hx
  exact (equivOfEq h2).trdeg_eq
theorem detIdentityEqPow {y : S.ι → Ω} (h : S.GeneralPositionImpl y) : (S.detIdentity_2 (S.eNNRealIdentity y)).relfinrank (S.detIdentity_2 y) = S.d ^ S.n := by
  have hdiscInProof_2 : S.subringInProof_3 y := h.ge
  have hm : algebraicIndependentEqZero (⊥ : IntermediateField k Ω) (Set.range y) = S.n := by
    rw [intermediateFieldIdentity_53]; exact (S.gEqZero hdiscInProof_2).1 h
  have key := S.detIdentityEqPow_2 ⊥ hdiscInProof_2 hm
  have hg : S.GeneralPositionImpl (S.eNNRealIdentity y) := (S.generalPositionIff hdiscInProof_2).2 h
  have torsionPoints : S.ringHomEqSupport ⊥ (S.eNNRealIdentity y) = S.ringHomEqSupport ⊥ y := S.botIdentity_7 (hg.trans h.symm)
  have hpos := S.valuePos_188 ⊥ hdiscInProof_2
  simp only [bot_sup_eq] at key
  rw [torsionPoints] at key
  exact Nat.eq_of_mul_eq_mul_right hpos key
theorem detIdentityBound_27 (z : S.ι → Ω) : S.detIdentity_2 (S.eNNRealIdentity z) ≤ S.detIdentity_2 z := by
  refine adjoin_le_iff.mpr ?_
  rintro _ ⟨i, rfl⟩
  show aeval z (S.F i) ∈ adjoin k (Set.range z)
  have : aeval z (S.F i) ∈ Algebra.adjoin k (Set.range z) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨S.F i, rfl⟩
  exact algebra_adjoin_le_adjoin k _ this

theorem detIdentityBound_11 (z : S.ι → Ω) (l : ℕ) : S.detIdentity_2 (S.eNNRealIdentity^[l] z) ≤ S.detIdentity_2 z := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.detIdentityBound_27 _).trans ih

theorem subringInProof_430 {y : S.ι → Ω} (h : S.subringInProof_3 y) (l : ℕ) : S.subringInProof_3 (S.eNNRealIdentity^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact ih.eNNRealIdentity

theorem rangeIdentity_180 (Ψ : IntermediateField k Ω) {z : S.ι → Ω} (h : S.subringInProof_3 z) :
    algebraicIndependentEqZero Ψ (Set.range (S.eNNRealIdentity z)) = algebraicIndependentEqZero Ψ (Set.range z) := by
  set A := adjoin Ψ (Set.range (S.eNNRealIdentity z)) with hA
  set B := adjoin Ψ (Set.range z) with hB
  have hAB : A ≤ B := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    have h1 := S.detIdentityBound_27 z (subset_adjoin k _ ⟨i, rfl⟩)
    have h2 : S.detIdentity_2 z ≤ B.restrictScalars k :=
      adjoin_le_iff.mpr (fun x hx => subset_adjoin Ψ _ hx)
    exact h2 h1
  have hle : Algebra.adjoin k (Set.range (S.eNNRealIdentity z)) ≤ (A.restrictScalars k).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact subset_adjoin Ψ _ ⟨i, rfl⟩)
  let φ : Algebra.adjoin k (Set.range (S.eNNRealIdentity z)) →+* A :=
    { toFun := fun r => ⟨r.1, hle r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hint : ∀ x ∈ Set.range z, IsIntegral A x := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, hp, hpx⟩ := S.isIntegralAdjoin_6 h i
    refine ⟨p.map φ, hp.map φ, ?_⟩
    have hφ : (algebraMap A Ω).comp φ = algebraMap (Algebra.adjoin k (Set.range (S.eNNRealIdentity z))) Ω :=
      RingHom.ext fun _ => rfl
    rw [Polynomial.eval₂_map, hφ]
    exact hpx
  let C := adjoin A (Set.range z)
  have hC : Algebra.IsAlgebraic A C := isAlgebraic_adjoin hint
  have hBC : B ≤ C.restrictScalars Ψ := adjoin_le_iff.mpr (fun x hx => subset_adjoin A _ hx)
  let B' := extendScalars hAB
  have halg : Algebra.IsAlgebraic A B' := by
    refine ⟨fun x => ?_⟩
    have hx : IsAlgebraic A (⟨x.1, hBC x.2⟩ : C) := Algebra.IsAlgebraic.isAlgebraic _
    have hx' : IsAlgebraic A (x.1 : Ω) :=
      (IntermediateField.isAlgebraic_iff (x := (⟨x.1, hBC x.2⟩ : C))).mp hx
    exact IntermediateField.isAlgebraic_iff.mpr hx'
  have : FaithfulSMul Ψ A :=
    (faithfulSMul_iff_algebraMap_injective Ψ A).mpr (algebraMap Ψ A).injective
  have : FaithfulSMul A B' :=
    (faithfulSMul_iff_algebraMap_injective A B').mpr (algebraMap A B').injective
  have coeffInProof_52 := trdeg_add_eq (A := B') Ψ A
  have h0 : Algebra.trdeg A B' = 0 := trdeg_eq_zero_iff.mpr halg
  rw [h0, add_zero] at coeffInProof_52
  let e : B' ≃ₐ[Ψ] B :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl,
      commutes' := fun _ => rfl }
  show Algebra.trdeg Ψ A = Algebra.trdeg Ψ B
  rw [coeffInProof_52]
  exact e.trdeg_eq

theorem rangeIdentity_262 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.subringInProof_3 y) (l : ℕ) :
    algebraicIndependentEqZero Ψ (Set.range (S.eNNRealIdentity^[l] y)) = algebraicIndependentEqZero Ψ (Set.range y) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', S.rangeIdentity_180 Ψ (S.subringInProof_430 h l), ih]


theorem detIdentityEqPow_4 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.subringInProof_3 y) {m : ℕ} (hm : algebraicIndependentEqZero Ψ (Set.range y) = m) (l : ℕ) :
    (Ψ ⊔ S.detIdentity_2 (S.eNNRealIdentity^[l] y)).relfinrank (Ψ ⊔ S.detIdentity_2 y) * S.ringHomEqSupport Ψ (S.eNNRealIdentity^[l] y) = S.d ^ (l * m) * S.ringHomEqSupport Ψ y := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hdiscInProof_2 := S.subringInProof_430 h l
    have key := S.detIdentityEqPow_2 Ψ hdiscInProof_2 ((S.rangeIdentity_262 Ψ h l).trans hm)
    have le1Impl : Ψ ⊔ S.detIdentity_2 (S.eNNRealIdentity (S.eNNRealIdentity^[l] y)) ≤ Ψ ⊔ S.detIdentity_2 (S.eNNRealIdentity^[l] y) :=
      sup_le_sup_left (S.detIdentityBound_27 _) Ψ
    have le2Impl : Ψ ⊔ S.detIdentity_2 (S.eNNRealIdentity^[l] y) ≤ Ψ ⊔ S.detIdentity_2 y :=
      sup_le_sup_left (S.detIdentityBound_11 y l) Ψ
    rw [Function.iterate_succ_apply', ← relfinrank_mul_relfinrank le1Impl le2Impl]
    calc _ = ((Ψ ⊔ S.detIdentity_2 (S.eNNRealIdentity (S.eNNRealIdentity^[l] y))).relfinrank (Ψ ⊔ S.detIdentity_2 (S.eNNRealIdentity^[l] y)) *
          S.ringHomEqSupport Ψ (S.eNNRealIdentity (S.eNNRealIdentity^[l] y))) * (Ψ ⊔ S.detIdentity_2 (S.eNNRealIdentity^[l] y)).relfinrank (Ψ ⊔ S.detIdentity_2 y) := by
          ring
      _ = S.d ^ m * ((Ψ ⊔ S.detIdentity_2 (S.eNNRealIdentity^[l] y)).relfinrank (Ψ ⊔ S.detIdentity_2 y) *
          S.ringHomEqSupport Ψ (S.eNNRealIdentity^[l] y)) := by rw [key]; ring
      _ = _ := by rw [ih]; ring
theorem subringInProof_492 {w : S.ι → Ω} (h : S.GeneralPositionImpl w) : S.subringInProof_3 w := by
  have h' : colLeSpan k w = S.I := h
  show S.I ≤ colLeSpan k w
  rw [h']

theorem generalPosition_11 (l : ℕ) {y : S.ι → Ω} (h : S.GeneralPositionImpl y) : S.GeneralPositionImpl (S.eNNRealIdentity^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.generalPositionIff (S.subringInProof_492 ih)).mpr ih

theorem detIdentityBound_16 (w : S.ι → Ω) : S.detIdentity_2 (S.eNNRealIdentity w) ≤ S.detIdentity_2 w := by
  unfold TwoLeIdealMvPolynomialTrdegData.detIdentity_2
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨j, rfl⟩
  have hj : S.eNNRealIdentity w j ∈ Algebra.adjoin k (Set.range w) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨S.F j, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin k _ hj

theorem detIdentityBound_13 (l : ℕ) (w : S.ι → Ω) : S.detIdentity_2 (S.eNNRealIdentity^[l] w) ≤ S.detIdentity_2 w := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.detIdentityBound_16 _).trans ih

theorem detIdentityEqPow_3 (l : ℕ) {y : S.ι → Ω} (h : S.GeneralPositionImpl y) :
    (S.detIdentity_2 (S.eNNRealIdentity^[l] y)).relfinrank (S.detIdentity_2 y) = S.d ^ (l * S.n) := by
  induction l with
  | zero => simp [IntermediateField.relfinrank_self]
  | succ l ih =>
    rw [Function.iterate_succ_apply', ← IntermediateField.relfinrank_mul_relfinrank
      (S.detIdentityBound_16 _) (S.detIdentityBound_13 l y), ih,
      S.detIdentityEqPow (S.generalPosition_11 l h)]
    ring

theorem oMembership_27 (l : ℕ) (y : S.ι → Ω) (h : S.subringInProof_3 y) (O : ValuationSubring Ω)
    (hO : ∀ a ∈ Algebra.adjoin k (Set.range (S.eNNRealIdentity^[l] y)), a ∈ O) (i : S.ι) : y i ∈ O := by
  induction l generalizing y i with
  | zero => exact hO _ (Algebra.subset_adjoin ⟨i, rfl⟩)
  | succ l ih =>
    have h1 : ∀ j, S.eNNRealIdentity y j ∈ O := fun j => ih (S.eNNRealIdentity y) h.eNNRealIdentity hO j
    have h2 : ∀ a ∈ Algebra.adjoin k (Set.range (S.eNNRealIdentity y)), a ∈ O := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact h1 j
      | algebraMap c =>
        exact hO _ (Subalgebra.algebraMap_mem _ c)
      | add x x' _ _ hx hx' => exact O.add_mem _ _ hx hx'
      | mul x x' _ _ hx hx' => exact O.mul_mem _ _ hx hx'
    exact (D.isIntegralIffMonic _ _).mp (S.isIntegralAdjoin_6 h i) O h2

theorem isIntegralAdjoin_50 (l : ℕ) {y : S.ι → Ω} (h : S.subringInProof_3 y) (i : S.ι) :
    IsIntegral (Algebra.adjoin k (Set.range (S.eNNRealIdentity^[l] y))) (y i) :=
  (D.isIntegralIffMonic _ _).mpr fun O hO => S.oMembership_27 l y h O hO i

theorem isIntegrallyClosedAdjoin_2 {w : S.ι → Ω} (h : S.GeneralPositionImpl w) :
    IsIntegrallyClosed (Algebra.adjoin k (Set.range w)) := by
  have h' : colLeSpan k w = S.I := h
  have hk : S.I = RingHom.ker (aeval w : S.R →ₐ[k] Ω).rangeRestrict := by
    rw [AlgHom.ker_rangeRestrict]
    exact h'.symm
  let e1 : (S.R ⧸ S.I) ≃ₐ[k] (aeval w : S.R →ₐ[k] Ω).range :=
    (Ideal.quotientEquivAlgOfEq k hk).trans
      (Ideal.quotientKerAlgEquivOfSurjective (aeval w : S.R →ₐ[k] Ω).rangeRestrict_surjective)
  let e2 : Algebra.adjoin k (Set.range w) ≃ₐ[k] (aeval w : S.R →ₐ[k] Ω).range :=
    Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval k w)
  have := S.normal
  exact IsIntegrallyClosed.of_equiv (e1.trans e2.symm).toRingEquiv

theorem aevalEqEncard (l : ℕ) (z : S.ι → Ω) : {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[l] y = z}.ncard ≤ S.d ^ (l * S.n) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp only [Function.iterate_zero, id_eq, zero_mul, pow_zero]
    calc _ ≤ ({z} : Set (S.ι → Ω)).ncard :=
          Set.ncard_le_ncard (fun y hy => hy.2) (Set.finite_singleton z)
      _ = 1 := Set.ncard_singleton z
  obtain ⟨G, hG, -⟩ := S.aevalEqPush l hl
  obtain ⟨Ω₀, _, _, y₀, hy₀, -⟩ := S.appIdentity_2
  have hu : (fun a => aeval y₀ (G a)) = S.eNNRealIdentity^[l] y₀ := hG Ω₀ y₀
  have hn : IsIntegrallyClosed (Algebra.adjoin k (Set.range fun a => aeval y₀ (G a))) := by
    rw [hu]
    exact S.isIntegrallyClosedAdjoin_2 (S.generalPosition_11 l hy₀)
  have hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y₀ (G a))) (y₀ i) := by
    rw [hu]
    exact S.isIntegralAdjoin_50 l (S.subringInProof_492 hy₀)
  have key := D.aevalEqEncard y₀ G hn hi Ω z
  have hsetImpl : {y' : S.ι → Ω | colLeSpan k y₀ ≤ colLeSpan k y' ∧ ∀ a, aeval y' (G a) = z a} =
      {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[l] y = z} := by
    ext y'
    have h0 : colLeSpan k y₀ = S.I := hy₀
    simp only [Set.mem_ofPred_eq]
    rw [h0, ← hG Ω y', funext_iff]
    exact Iff.rfl
  have hr : (adjoin k (Set.range (S.eNNRealIdentity^[l] y₀))).relfinrank (adjoin k (Set.range y₀)) =
      S.d ^ (l * S.n) := S.detIdentityEqPow_3 l hy₀
  rw [hsetImpl, hu, hr] at key
  have hfin := Set.finite_of_encard_le_coe key
  rw [← hfin.cast_ncard_eq] at key
  exact_mod_cast key
theorem aevalEqPow_11 (u : ℕ) : ∃ G : S.ι → S.R, ∀ (K : Type) [Field K] [Algebra k K]
    (y : S.ι → K) (i : S.ι), aeval y (G i) = S.eNNRealIdentity^[u] y i := by
  induction u with
  | zero => exact ⟨X, fun K _ _ y i => by simp⟩
  | succ u ih =>
    obtain ⟨G, hG⟩ := ih
    refine ⟨fun i => bind₁ G (S.F i), fun K _ _ y i => ?_⟩
    rw [Function.iterate_succ_apply', aeval_bind₁]
    have hfunImpl : (fun j => aeval y (G j)) = S.eNNRealIdentity^[u] y := funext (hG K y)
    rw [hfunImpl]
    rfl

theorem subringInProof_497 {y : S.ι → Ω} (h : S.subringInProof_3 y) (l : ℕ) : S.subringInProof_3 (S.eNNRealIdentity^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact ih.eNNRealIdentity

theorem detIdentityBound_17 (z : S.ι → Ω) : S.detIdentity_2 (S.eNNRealIdentity z) ≤ S.detIdentity_2 z := by
  refine adjoin_le_iff.mpr ?_
  rintro _ ⟨i, rfl⟩
  show aeval z (S.F i) ∈ adjoin k (Set.range z)
  have : aeval z (S.F i) ∈ Algebra.adjoin k (Set.range z) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨S.F i, rfl⟩
  exact algebra_adjoin_le_adjoin k _ this

theorem detIdentityBound_34 (z : S.ι → Ω) (l : ℕ) : S.detIdentity_2 (S.eNNRealIdentity^[l] z) ≤ S.detIdentity_2 z := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.detIdentityBound_17 _).trans ih

theorem maxIdentity_176 {y : S.ι → Ω} (h : S.subringInProof_3 y) (O : ValuationSubring Ω) (hO : Over k O)
    (u : ℕ) : max 1 (valueGroupInProof O fun i => S.eNNRealIdentity^[u] y (.inl i)) =
      max 1 (valueGroupInProof O fun i => y (.inl i)) ^ (S.d ^ u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Function.iterate_succ_apply']
    have key := S.pole Ω (S.eNNRealIdentity^[u] y) O hO (S.subringInProof_497 h u)
    have hfunImpl : (fun i => S.eNNRealIdentity (S.eNNRealIdentity^[u] y) (.inl i)) =
        fun i => aeval (S.eNNRealIdentity^[u] y) (S.F (.inl i)) := rfl
    rw [hfunImpl, key, ih, ← pow_mul, pow_succ]

theorem valuationLeMax_8 (t : Fin S.n → Ω) (O : ValuationSubring Ω) (hO : Over k O) {x : Ω}
    (hx : x ∈ Submodule.span k (Set.range t)) : O.valuation x ≤ max 1 (valueGroupInProof O t) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i))
  | zero => simp
  | add x z _ _ hx hz => exact (Valuation.map_add _ _ _).trans (max_le hx hz)
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    have hc : O.valuation (algebraMap k Ω c) ≤ 1 := by
      rw [O.valuation_le_one_iff]; exact hO c
    exact (mul_le_of_le_one_left' hc).trans hx

theorem overIntermediateField (O : ValuationSubring Ω) (hO : Over k O) :
    Over (⊥ : IntermediateField k Ω) O := by
  intro c
  obtain ⟨c', hc'⟩ := IntermediateField.mem_bot.mp c.2
  show (c : Ω) ∈ O
  rw [← hc']
  exact hO c'

theorem overInProof_20 (O : ValuationSubring Ω)
    (hO : Over (⊥ : IntermediateField k Ω) O) : Over k O := fun c =>
  hO ⟨algebraMap k Ω c, IntermediateField.algebraMap_mem _ c⟩

theorem inlMemO_3 (y : S.ι → Ω) (O : ValuationSubring Ω) {α : Type} [Fintype α]
    (a : α → Ω) (ha : ∀ i, a i ∈ O) {e : ℕ} (he : 0 < e)
    (hrel : max 1 (valueGroupInProof O a) = max 1 (valueGroupInProof O fun i => y (.inl i)) ^ e) (j : Fin S.n) :
    y (.inl j) ∈ O := by
  have h1 : valueGroupInProof O a ≤ 1 := Finset.sup_le fun i _ => (O.valuation_le_one_iff _).mpr (ha i)
  rw [max_eq_left h1] at hrel
  have h3 : max 1 (valueGroupInProof O fun i => y (.inl i)) ≤ 1 := by
    by_contra hc
    push Not at hc
    have h4 := one_lt_pow' hc he.ne'
    rw [← hrel] at h4
    exact lt_irrefl _ h4
  rw [← O.valuation_le_one_iff]
  exact (Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ j)).trans
    ((le_max_right _ _).trans h3)

theorem isIntegralGtInl {y : S.ι → Ω} (h : S.subringInProof_3 y) (i : S.ι) :
    IsIntegral (Algebra.adjoin k (Set.range fun j => y (.inl j))) (y i) := by
  set E₀ := Algebra.adjoin k (Set.range fun j => y (.inl j))
  have hmem : ∀ j, y (.inl j) ∈ E₀ := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  rcases i with i | j
  · exact isIntegral_algebraMap (R := E₀) (A := Ω) (x := ⟨_, hmem i⟩)
  · obtain ⟨χ, hχ, hI⟩ := S.integral j
    have h1 := RingHom.mem_ker.mp (h hI)
    let φ : MvPolynomial (Fin S.n) k →+* E₀ := eval₂Hom (algebraMap k E₀) fun j => ⟨_, hmem j⟩
    refine ⟨χ.map φ, hχ.map φ, ?_⟩
    have hφ : (algebraMap E₀ Ω).comp φ =
        (aeval y).toRingHom.comp (rename Sum.inl : _ →ₐ[k] S.R).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
      · simp only [φ, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, rename_C, aeval_C]
        rfl
      · simp [φ]
    have hy : y (.inr j) = (aeval y : S.R →ₐ[k] Ω).toRingHom (X (.inr j)) := by simp
    rw [Polynomial.eval₂_map, hφ, hy, ← Polynomial.hom_eval₂]
    exact h1

theorem isIntegralAdjoin_43 {y : S.ι → Ω} (h : S.subringInProof_3 y) {α : Type} (a : α → Ω)
    (ha : ∀ O : ValuationSubring Ω, Over k O → (∀ i, a i ∈ O) → ∀ j, y (.inl j) ∈ O) (i : S.ι) :
    IsIntegral (Algebra.adjoin k (Set.range a)) (y i) := by
  rw [ValuationHeightToolkit.D.isIntegralIffMonic]
  intro O hA
  have hO : Over k O := fun c => hA _ (Subalgebra.algebraMap_mem _ c)
  have hinl := ha O hO (fun i => hA _ (Algebra.subset_adjoin ⟨i, rfl⟩))
  have hE : ∀ x ∈ Algebra.adjoin k (Set.range fun j => y (.inl j)), x ∈ O := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hinl j
    | algebraMap c => exact hO c
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  exact (ValuationHeightToolkit.D.isIntegralIffMonic _ (y i)).mp (S.isIntegralGtInl h i) O hE

omit [IsAlgClosed k] in
theorem intermediateFieldIdentity_38 (s : Set Ω) : algebraicIndependentEqZero (⊥ : IntermediateField k Ω) s = algebraicIndependentEqZero k s := by
  unfold algebraicIndependentEqZero
  have h0 : Algebra.trdeg k (⊥ : IntermediateField k Ω) = 0 := trdeg_eq_zero_iff.mpr inferInstance
  have : FaithfulSMul k (⊥ : IntermediateField k Ω) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap k (⊥ : IntermediateField k Ω)).injective
  have : FaithfulSMul (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s)).injective
  have h1 := trdeg_add_eq k (⊥ : IntermediateField k Ω) (A := adjoin (⊥ : IntermediateField k Ω) s)
  rw [h0, zero_add] at h1
  rw [h1]
  have h2 : (adjoin (⊥ : IntermediateField k Ω) s).restrictScalars k = adjoin k s := by
    rw [restrictScalars_adjoin_eq_sup, bot_sup_eq]
  rw [← h2]
  rfl

omit [IsAlgClosed k] in
theorem rangeIdentity_236 (Ψ : IntermediateField k Ω) {α β : Type} (a : α → Ω) (b : β → Ω)
    (hab : ∀ i, a i ∈ adjoin Ψ (Set.range b))
    (hint : ∀ j, IsIntegral (Algebra.adjoin k (Set.range a)) (b j)) :
    algebraicIndependentEqZero Ψ (Set.range a) = algebraicIndependentEqZero Ψ (Set.range b) := by
  set A := adjoin Ψ (Set.range a) with hA
  set B := adjoin Ψ (Set.range b) with hB
  have hAB : A ≤ B := adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hab i)
  have hle : Algebra.adjoin k (Set.range a) ≤ (A.restrictScalars k).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact subset_adjoin Ψ _ ⟨i, rfl⟩)
  let φ : Algebra.adjoin k (Set.range a) →+* A :=
    { toFun := fun r => ⟨r.1, hle r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hint' : ∀ x ∈ Set.range b, IsIntegral A x := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨p, hp, hpx⟩ := hint j
    refine ⟨p.map φ, hp.map φ, ?_⟩
    have hφ : (algebraMap A Ω).comp φ = algebraMap (Algebra.adjoin k (Set.range a)) Ω :=
      RingHom.ext fun _ => rfl
    rw [Polynomial.eval₂_map, hφ]
    exact hpx
  let C := adjoin A (Set.range b)
  have hC : Algebra.IsAlgebraic A C := isAlgebraic_adjoin hint'
  have hBC : B ≤ C.restrictScalars Ψ := adjoin_le_iff.mpr (fun x hx => subset_adjoin A _ hx)
  let B' := extendScalars hAB
  have halg : Algebra.IsAlgebraic A B' := by
    refine ⟨fun x => ?_⟩
    have hx : IsAlgebraic A (⟨x.1, hBC x.2⟩ : C) := Algebra.IsAlgebraic.isAlgebraic _
    have hx' : IsAlgebraic A (x.1 : Ω) :=
      (IntermediateField.isAlgebraic_iff (x := (⟨x.1, hBC x.2⟩ : C))).mp hx
    exact IntermediateField.isAlgebraic_iff.mpr hx'
  have : FaithfulSMul Ψ A :=
    (faithfulSMul_iff_algebraMap_injective Ψ A).mpr (algebraMap Ψ A).injective
  have : FaithfulSMul A B' :=
    (faithfulSMul_iff_algebraMap_injective A B').mpr (algebraMap A B').injective
  have coeffInProof_52 := trdeg_add_eq (A := B') Ψ A
  have h0 : Algebra.trdeg A B' = 0 := trdeg_eq_zero_iff.mpr halg
  rw [h0, add_zero] at coeffInProof_52
  let e : B' ≃ₐ[Ψ] B :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl,
      commutes' := fun _ => rfl }
  show Algebra.trdeg Ψ A = Algebra.trdeg Ψ B
  rw [coeffInProof_52]
  exact e.trdeg_eq

omit [IsAlgClosed k] in
theorem algebraicIndependent_40 {m : ℕ} (w : Fin m → Ω) (hw : algebraicIndependentEqZero k (Set.range w) = m) :
    AlgebraicIndependent k w := by
  set F := adjoin k (Set.range w)
  let x : Fin m → F := fun a => ⟨w a, subset_adjoin k _ ⟨a, rfl⟩⟩
  have htop : ∀ e : F, e ∈ adjoin k (Set.range x) := by
    intro e
    have hm : (e : Ω) ∈ (adjoin k (Set.range x)).map F.val := by
      rw [adjoin_map, ← Set.range_comp]
      exact e.2
    obtain ⟨e', heImpl, hee'⟩ := hm
    have : e' = e := Subtype.val_injective hee'
    exact this ▸ heImpl
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact ⟨fun e => isAlgebraic_algebraMap (⟨e, htop e⟩ : adjoin k (Set.range x))⟩
  have : FaithfulSMul k F :=
    (faithfulSMul_iff_algebraMap_injective k F).mpr (algebraMap k F).injective
  have hle : Cardinal.mk (Fin m) ≤ Algebra.trdeg k F := by
    rw [Cardinal.mk_fin]
    exact (show Algebra.trdeg k F = m from hw).ge
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k x hle
  exact hb.1.map' (f := F.val) Subtype.val_injective

theorem ncardLePow_5 {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) {m : ℕ} (hm : Algebra.trdeg k (S.R ⧸ D) = m) :
    ∃ C : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (u : ℕ) (z : S.ι → Ω),
      {y | D ≤ colLeSpan k y ∧ S.eNNRealIdentity^[u] y = z}.ncard ≤ C * S.d ^ (u * m) := by
  classical
  obtain ⟨K, _, _, _, y₀, hy₀⟩ := ValuationHeightToolkit.D.valuationIdentity_4 h
  have hdiscInProof_2 : S.subringInProof_3 y₀ := by unfold subringInProof_3; rw [hy₀]; exact h'
  refine ⟨S.ringHomEqSupport ⊥ y₀, fun Ω' _ _ u z => ?_⟩
  have hm0 : algebraicIndependentEqZero (⊥ : IntermediateField k K) (Set.range y₀) = m := by
    rw [intermediateFieldIdentity_38, ValuationHeightToolkit.D.trdegIdentity, hy₀, hm]
  have hd : 0 < S.d ^ u := pow_pos (by have := S.two_le; omega) u
  have minpolyInProof_5 : ∀ x ∈ S.detIdentity_2 y₀, x ∈ adjoin (⊥ : IntermediateField k K) (Set.range y₀) := by
    intro x hx
    have hle : S.detIdentity_2 y₀ ≤ (adjoin (⊥ : IntermediateField k K) (Set.range y₀)).restrictScalars k :=
      adjoin_le_iff.mpr (fun x hx => subset_adjoin (⊥ : IntermediateField k K) _ hx)
    exact hle hx
  set t : Fin S.n → K := fun i => S.eNNRealIdentity^[u] y₀ (.inl i) with ht
  have htmemImpl : ∀ i, t i ∈ S.detIdentity_2 y₀ := fun i =>
    S.detIdentityBound_34 y₀ u (subset_adjoin k _ ⟨.inl i, rfl⟩)
  have valuationWithZero_4 : ∀ O : ValuationSubring K, Over k O →
      max 1 (valueGroupInProof O t) = max 1 (valueGroupInProof O fun i => y₀ (.inl i)) ^ (S.d ^ u) :=
    fun O hO => S.maxIdentity_176 hdiscInProof_2 O hO u
  have hIsIntegralIdentity_17 : ∀ j, IsIntegral (Algebra.adjoin k (Set.range t)) (y₀ j) :=
    S.isIntegralAdjoin_43 hdiscInProof_2 t
      (fun O hO hO' => S.inlMemO_3 y₀ O t hO' hd (valuationWithZero_4 O hO))
  have htrImpl : algebraicIndependentEqZero (⊥ : IntermediateField k K) (Set.range t) = m :=
    (rangeIdentity_236 ⊥ t y₀ (fun i => minpolyInProof_5 _ (htmemImpl i)) hIsIntegralIdentity_17).trans hm0
  obtain ⟨w, hLam_7, hwv⟩ := ValuationHeightToolkit.D.valueGroupLeMax (⊥ : IntermediateField k K) t htrImpl
  have hSMembershipIdentity_2 : ∀ a, w a ∈ S.detIdentity_2 y₀ := fun a =>
    (Submodule.span_le (p := (S.detIdentity_2 y₀).toSubalgebra.toSubmodule)).mpr
      (by rintro _ ⟨i, rfl⟩; exact htmemImpl i) (hLam_7 a)
  have hrel : ∀ O : ValuationSubring K, Over k O →
      max 1 (valueGroupInProof O w) = max 1 (valueGroupInProof O fun i => y₀ (.inl i)) ^ (S.d ^ u) := by
    intro O hO
    rw [← valuationWithZero_4 O hO]
    apply le_antisymm
    · exact max_le le_sup_left
        (Finset.sup_le fun a _ => S.valuationLeMax_8 t O hO (hLam_7 a))
    · exact max_le le_sup_left (hwv O (overIntermediateField O hO))
  have hIsIntegralIdentity_10 : ∀ j, IsIntegral (Algebra.adjoin k (Set.range w)) (y₀ j) :=
    S.isIntegralAdjoin_43 hdiscInProof_2 w
      (fun O hO hO' => S.inlMemO_3 y₀ O w hO' hd (hrel O hO))
  have hRangeIdentity_33 : algebraicIndependentEqZero k (Set.range w) = m := by
    rw [← intermediateFieldIdentity_38]
    exact (rangeIdentity_236 ⊥ w y₀ (fun a => minpolyInProof_5 _ (hSMembershipIdentity_2 a)) hIsIntegralIdentity_10).trans hm0
  have hind := algebraicIndependent_40 w hRangeIdentity_33
  obtain ⟨-, hdegImpl⟩ := S.adjoinEqPow ⊥ hdiscInProof_2 hm0 w hSMembershipIdentity_2 (S.d ^ u) hd
    (fun O hO => hrel O (overInProof_20 O hO))
  rw [bot_sup_eq, bot_sup_eq] at hdegImpl
  obtain ⟨G, hG⟩ := S.aevalEqPow_11 u
  choose c hc using fun a => (Submodule.mem_span_range_iff_exists_fun k).mp (hLam_7 a)
  let P : Fin m → S.R := fun a => ∑ i, c a i • G (.inl i)
  have hP : ∀ (K' : Type) [Field K'] [Algebra k K'] (y : S.ι → K') (a : Fin m),
      aeval y (P a) = ∑ i, c a i • S.eNNRealIdentity^[u] y (.inl i) := by
    intro K' _ _ y a
    simp [P, map_sum, map_smul, hG]
  have hMvPolynomialEqZero_2 : (fun a => aeval y₀ (P a)) = w := funext fun a => by rw [hP]; exact hc a
  have hn : IsIntegrallyClosed (Algebra.adjoin k (Set.range fun a => aeval y₀ (P a))) := by
    rw [hMvPolynomialEqZero_2]
    exact IsIntegrallyClosed.of_equiv hind.aevalEquiv.toRingEquiv
  have hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y₀ (P a))) (y₀ i) := by
    rw [hMvPolynomialEqZero_2]; exact hIsIntegralIdentity_10
  have hcard := ValuationHeightToolkit.D.aevalEqEncard y₀ P hn hi Ω' (fun a => ∑ i, c a i • z (.inl i))
  rw [hMvPolynomialEqZero_2] at hcard
  have hsub : {y | D ≤ colLeSpan k y ∧ S.eNNRealIdentity^[u] y = z} ⊆
      {y' : S.ι → Ω' | colLeSpan k y₀ ≤ colLeSpan k y' ∧ ∀ a, aeval y' (P a) = ∑ i, c a i • z (.inl i)} := by
    rintro y ⟨hy1, hy2⟩
    refine ⟨by rw [hy₀]; exact hy1, fun a => ?_⟩
    rw [hP, hy2]
  have hfin := (Set.encard_le_encard hsub).trans hcard
  have hvalImpl : (adjoin k (Set.range w)).relfinrank (adjoin k (Set.range y₀)) =
      S.ringHomEqSupport ⊥ y₀ * S.d ^ (u * m) := by
    rw [show adjoin k (Set.range y₀) = S.detIdentity_2 y₀ from rfl, hdegImpl, pow_mul]
    ring
  rw [hvalImpl] at hfin
  rw [Set.ncard_def]
  exact ENat.toNat_le_of_le_natCast hfin
def IntermediateFieldFiniteDimensional (g : S.R) (H : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (O : ValuationSubring Ω),
  Over k O → S.subringInProof_3 y → O.valuation (aeval y g) ≤ max 1 (valueGroupInProof O fun i => y (.inl i)) ^ H
theorem cBound_28 {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (p : Polynomial K) (hp : p.Monic) {x : K} (hx : p.eval x = 0) {C : Γ}
    (hC : 1 ≤ C) (h : ∀ i < p.natDegree, v (p.coeff i) ≤ C ^ (p.natDegree - i)) : v x ≤ C := by
  by_contra hlt
  rw [not_le] at hlt
  have hx0 : v x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hC.trans hlt.le))
  have hsum : v (∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i) < v (x ^ p.natDegree) := by
    apply Valuation.map_sum_lt _ (by rw [map_pow]; exact pow_ne_zero _ hx0)
    intro i hi
    have hi' : i < p.natDegree := Finset.mem_range.mp hi
    have hpos : p.natDegree - i ≠ 0 := by omega
    rw [map_mul, map_pow, map_pow]
    calc v (p.coeff i) * v x ^ i ≤ C ^ (p.natDegree - i) * v x ^ i :=
          mul_le_mul' (h i hi') le_rfl
      _ < v x ^ (p.natDegree - i) * v x ^ i :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt zero_le hpos)
            (pow_pos (zero_lt_iff.mpr hx0) _)
      _ = v x ^ p.natDegree := by rw [← pow_add]; congr 1; omega
  have heq : p.eval x = x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul,
      add_comm]
  have := Valuation.map_add_eq_of_lt_left v hsum
  rw [← heq, hx, map_zero, map_pow] at this
  exact pow_ne_zero _ hx0 this.symm

theorem valuationLeTotalDegree {L σ : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (w : σ → L) {B : O.ValueGroup} (hB : 1 ≤ B) (hw : ∀ s, O.valuation (w s) ≤ B)
    (P : MvPolynomial σ k) : O.valuation (aeval w P) ≤ B ^ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  apply Valuation.map_sum_le
  intro d hd
  rw [map_mul, map_prod]
  calc O.valuation (algebraMap k L (P.coeff d)) * ∏ i ∈ d.support, O.valuation (w i ^ d i)
        ≤ 1 * ∏ i ∈ d.support, B ^ d i := by
          apply mul_le_mul' ((O.valuation_le_one_iff _).mpr (hO _))
          apply Finset.prod_le_prod'
          intro i _
          rw [map_pow]
          exact pow_le_pow_left' (hw i) _
    _ = B ^ (d.sum fun _ e => e) := by rw [one_mul, Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ B ^ P.totalDegree := pow_le_pow_right' hB (le_totalDegree hd)

theorem existsIntegralRange (g : S.R) : ∃ H, S.IntermediateFieldFiniteDimensional g H := by
  choose χ hOptionEquivLeftEqBy hχ using S.integral
  let T : Fin S.M → ℕ := fun j =>
    (Finset.range ((χ j).natDegree + 1)).sup fun i => ((χ j).coeff i).totalDegree
  refine ⟨(1 + ∑ j, T j) * g.totalDegree, ?_⟩
  intro Ω _ _ y O hO hy
  have hB : (1 : O.ValueGroup) ≤ max 1 (valueGroupInProof O fun i => y (.inl i)) := le_max_left _ _
  set B := max 1 (valueGroupInProof O fun i => y (.inl i)) with hBdefImpl
  have hl : ∀ i, O.valuation (y (.inl i)) ≤ B := fun i =>
    le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ i))
  have hr : ∀ j, O.valuation (y (.inr j)) ≤ B ^ T j := by
    intro j
    have hm := (hOptionEquivLeftEqBy j).map (aeval fun i => y (.inl i) : MvPolynomial (Fin S.n) k →ₐ[k] Ω).toRingHom
    apply cBound_28 O.valuation _ hm _ (one_le_pow₀ hB)
    · intro i hi
      rw [(hOptionEquivLeftEqBy j).natDegree_map] at hi ⊢
      rw [Polynomial.coeff_map]
      have hT : ((χ j).coeff i).totalDegree ≤ T j :=
        Finset.le_sup (f := fun i => ((χ j).coeff i).totalDegree) (Finset.mem_range.mpr (by omega))
      calc _ ≤ B ^ ((χ j).coeff i).totalDegree :=
            valuationLeTotalDegree O hO _ hB (fun i => hl i) _
        _ ≤ B ^ T j := pow_le_pow_right' hB hT
        _ = (B ^ T j) ^ 1 := (pow_one _).symm
        _ ≤ (B ^ T j) ^ ((χ j).natDegree - i) :=
            pow_le_pow_right' (one_le_pow₀ hB) (by omega)
    · have h0 := hy (hχ j)
      rw [colLeSpan, RingHom.mem_ker] at h0
      have h1 : (aeval y : S.R →ₐ[k] Ω).toRingHom
          (Polynomial.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr j)) (χ j)) = 0 := h0
      rw [Polynomial.hom_eval₂] at h1
      rw [Polynomial.eval_map]
      convert h1 using 2
      all_goals first | (ext <;> simp) | simp
  have hallImpl : ∀ s, O.valuation (y s) ≤ B ^ (1 + ∑ j, T j) := by
    rintro (i | j)
    · exact (hl i).trans (by
        simpa using pow_le_pow_right' hB (Nat.le_add_right 1 (∑ j, T j)))
    · refine (hr j).trans (pow_le_pow_right' hB ?_)
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Nat.le_add_left _ _)
  calc O.valuation (aeval y g) ≤ (B ^ (1 + ∑ j, T j)) ^ g.totalDegree :=
        valuationLeTotalDegree O hO y (one_le_pow₀ hB) hallImpl g
    _ = B ^ ((1 + ∑ j, T j) * g.totalDegree) := (pow_mul _ _ _).symm
theorem rankLePow (hS : S.lamInProof) (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.GeneralPositionImpl y) {m : ℕ} (hm : algebraicIndependentEqZero Ψ (Set.range y) = m) : ∃ C : ℕ,
    ∀ H, Module.rank Ψ (Submodule.span Ψ {a | ∃ g, S.IntermediateFieldFiniteDimensional g H ∧ a = aeval y g}) ≤ (C * (H + 1) ^ m : ℕ) :=
  by exact D.rankLePow S hS S.existsIntegralRange Ψ h hm

theorem isPrimeEqCardinal {D : Ideal S.R} (hD : S.IsPrimeTrdegCondition D) : D.IsPrime ∧ S.I ≤ D ∧ 0 < S.n ∧
    Algebra.trdeg k (S.R ⧸ D) = ((S.n - 1 : ℕ) : Cardinal) := by
  obtain ⟨h1, h2, h⟩ := hD
  have hlt : Algebra.trdeg k (S.R ⧸ D) < Cardinal.aleph0 :=
    lt_of_le_of_lt le_self_add (by rw [h]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.1 hlt
  rw [ha] at h ⊢
  have e : a + 1 = S.n := by exact_mod_cast h
  refine ⟨h1, h2, by omega, ?_⟩
  congr 1
  omega
theorem subringLePow_3 {g : S.R} (hg : g ∉ S.I) : ∃ C : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (u : ℕ) (z : S.ι → Ω),
    {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[u] y = z ∧ aeval y g = 0}.ncard * S.d ^ u ≤ C * S.d ^ (u * S.n) := by
  classical
  have hT := S.appIdentityIntermediateFieldMem hg
  have hex : ∀ D ∈ {D | S.IsPrimeTrdegCondition D ∧ g ∈ D}, ∃ C : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
      (u : ℕ) (z : S.ι → Ω),
        {y | D ≤ colLeSpan k y ∧ S.eNNRealIdentity^[u] y = z}.ncard ≤ C * S.d ^ (u * (S.n - 1)) :=
    fun D hD => S.ncardLePow_5 (S.isPrimeEqCardinal hD.1).1
      (S.isPrimeEqCardinal hD.1).2.1 (S.isPrimeEqCardinal hD.1).2.2.2
  choose! C hC using hex
  refine ⟨∑ D ∈ hT.toFinset, C D, fun Ω _ _ u z => ?_⟩
  have key : ∀ y : S.ι → Ω, S.subringInProof_3 y → aeval y g = 0 →
      ∃ D, S.IsPrimeTrdegCondition D ∧ g ∈ D ∧ D ≤ colLeSpan k y := by
    intro y hy hy0
    have hP : (colLeSpan k y).IsPrime := RingHom.ker_isPrime (aeval y : S.R →ₐ[k] Ω)
    have hgy : g ∈ colLeSpan k y := RingHom.mem_ker.2 hy0
    exact S.evalDistinct_3 hP hy hg hgy
  rcases Nat.eq_zero_or_pos S.n with hn | hn
  · have h0 : {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[u] y = z ∧ aeval y g = 0} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hy, -, hy0⟩
      obtain ⟨D, hD, -, -⟩ := key y hy hy0
      have := (S.isPrimeEqCardinal hD).2.2.1
      omega
    rw [h0, Set.ncard_empty, zero_mul]
    exact Nat.zero_le _
  · have hsub : {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[u] y = z ∧ aeval y g = 0} ⊆
        ⋃ D ∈ hT.toFinset, {y | D ≤ colLeSpan k y ∧ S.eNNRealIdentity^[u] y = z} := by
      rintro y ⟨hy, hyz, hy0⟩
      obtain ⟨D, hD, hDiscrEqOne, hDy⟩ := key y hy hy0
      exact Set.mem_iUnion₂.2 ⟨D, hT.mem_toFinset.2 ⟨hD, hDiscrEqOne⟩, hDy, hyz⟩
    have hfin : (⋃ D ∈ hT.toFinset, {y | D ≤ colLeSpan k y ∧ S.eNNRealIdentity^[u] y = z}).Finite := by
      refine (S.sMembership u z).subset fun y hy => ?_
      obtain ⟨D, hD, hDy, hyz⟩ := Set.mem_iUnion₂.1 hy
      exact ⟨le_trans (S.isPrimeEqCardinal (hT.mem_toFinset.1 hD).1).2.1 hDy, hyz⟩
    have hle : {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[u] y = z ∧ aeval y g = 0}.ncard ≤
        (∑ D ∈ hT.toFinset, C D) * S.d ^ (u * (S.n - 1)) :=
      calc _ ≤ (⋃ D ∈ hT.toFinset, {y | D ≤ colLeSpan k y ∧ S.eNNRealIdentity^[u] y = z}).ncard :=
            Set.ncard_le_ncard hsub hfin
        _ ≤ ∑ D ∈ hT.toFinset, {y | D ≤ colLeSpan k y ∧ S.eNNRealIdentity^[u] y = z}.ncard :=
            hT.toFinset.set_ncard_biUnion_le _
        _ ≤ ∑ D ∈ hT.toFinset, C D * S.d ^ (u * (S.n - 1)) :=
            Finset.sum_le_sum fun D hD => hC D (hT.mem_toFinset.1 hD) Ω u z
        _ = _ := (Finset.sum_mul _ _ _).symm
    have e : u * (S.n - 1) + u = u * S.n := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hn]
    calc _ ≤ (∑ D ∈ hT.toFinset, C D) * S.d ^ (u * (S.n - 1)) * S.d ^ u :=
          Nat.mul_le_mul_right _ hle
      _ = _ := by rw [mul_assoc, ← pow_add, e]

variable (hS : S.lamInProof)
omit [IsAlgClosed k] in
theorem aevalEqEval_48 (w : S.ι → Ω) (Q : Polynomial S.R) (i : S.ι) :
    aeval w (Q.eval₂ (bind₁ S.F).toRingHom (X i)) =
      Q.eval₂ (aeval (S.eNNRealIdentity w) : S.R →ₐ[k] Ω).toRingHom (w i) := by
  have hc : (aeval w : S.R →ₐ[k] Ω).toRingHom.comp (bind₁ S.F).toRingHom =
      (aeval (S.eNNRealIdentity w) : S.R →ₐ[k] Ω).toRingHom := by
    have : (aeval w : S.R →ₐ[k] Ω).comp (bind₁ S.F) = aeval (S.eNNRealIdentity w) :=
      MvPolynomial.algHom_ext fun j => by simp [eNNRealIdentity]
    rw [← this]; rfl
  have key := Polynomial.hom_eval₂ Q (bind₁ S.F).toRingHom (aeval w : S.R →ₐ[k] Ω).toRingHom (X i)
  rw [hc] at key
  have hx : (aeval w : S.R →ₐ[k] Ω).toRingHom (X i) = w i := aeval_X _ _
  rw [hx] at key
  exact key

theorem monicLeEval (i : S.ι) : ∃ Q : Polynomial S.R, Q.Monic ∧ Q.natDegree ≤ S.d ^ S.n ∧
    Q.eval₂ (bind₁ S.F).toRingHom (X i) ∈ S.I := by
  obtain ⟨Ω₀, _, _, y₀, hg, htop⟩ := S.appIdentity_2
  have hdiscInProof_2 : S.subringInProof_3 y₀ := by unfold subringInProof_3; rw [hg]
  have hga : S.GeneralPositionImpl (S.eNNRealIdentity y₀) := (S.generalPositionIff hdiscInProof_2).2 hg
  let f : S.R →ₐ[k] Algebra.adjoin k (Set.range (S.eNNRealIdentity y₀)) :=
    aeval fun j => ⟨S.eNNRealIdentity y₀ j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have hcomp : (Algebra.adjoin k (Set.range (S.eNNRealIdentity y₀))).val.comp f = aeval (S.eNNRealIdentity y₀) :=
    MvPolynomial.algHom_ext fun j => by simp [f]
  have hf : ∀ r, (f r : Ω₀) = aeval (S.eNNRealIdentity y₀) r := fun r =>
    congrArg (fun g : S.R →ₐ[k] Ω₀ => g r) hcomp
  have hsurj : Function.Surjective f := by
    rintro ⟨b, hb⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hb
    obtain ⟨r, hr⟩ := hb
    exact ⟨r, Subtype.ext ((hf r).trans hr)⟩
  have hkerImpl : RingHom.ker f = S.I := by
    ext r
    rw [RingHom.mem_ker, ← hga, colLeSpan, RingHom.mem_ker, ← hf]
    constructor
    · intro h0; rw [h0]; rfl
    · intro h0; exact Subtype.ext h0
  have : IsIntegrallyClosed (S.R ⧸ S.I) := S.normal
  have : IsIntegrallyClosed (Algebra.adjoin k (Set.range (S.eNNRealIdentity y₀))) := IsIntegrallyClosed.of_equiv
    ((Ideal.quotEquivOfEq hkerImpl.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hsurj).toRingEquiv)
  have hint : IsIntegral (Algebra.adjoin k (Set.range (S.eNNRealIdentity y₀))) (y₀ i) := S.isIntegralAdjoin_6 hdiscInProof_2 i
  have hfin : Module.finrank (adjoin k (Set.range (S.eNNRealIdentity y₀))) Ω₀ = S.d ^ S.n := by
    rw [← relfinrank_top_right, ← htop]; exact S.detIdentityEqPow hg
  have : FiniteDimensional (adjoin k (Set.range (S.eNNRealIdentity y₀))) Ω₀ :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact pow_pos (by have := S.two_le; omega) _)
  have hdegImpl : (minpoly (Algebra.adjoin k (Set.range (S.eNNRealIdentity y₀))) (y₀ i)).natDegree ≤ S.d ^ S.n := by
    open IntermediateField.algebraAdjoinAdjoin in
    have hminImpl := minpoly.isIntegrallyClosed_eq_field_fractions'
      (adjoin k (Set.range (S.eNNRealIdentity y₀))) hint
    have h1 := minpoly.natDegree_le (A := adjoin k (Set.range (S.eNNRealIdentity y₀))) (y₀ i)
    rw [hminImpl, (minpoly.monic hint).natDegree_map] at h1
    exact h1.trans hfin.le
  obtain ⟨Q, hQ, hNatDegreeLeN_2, isMaximalInProof_12⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := f.toRingHom) hsurj _) (minpoly.monic hint)
  refine ⟨Q, isMaximalInProof_12, hNatDegreeLeN_2 ▸ hdegImpl, ?_⟩
  rw [← hg, colLeSpan, RingHom.mem_ker, aevalEqEval_48]
  have hc : (aeval (S.eNNRealIdentity y₀) : S.R →ₐ[k] Ω₀).toRingHom =
      (algebraMap (Algebra.adjoin k (Set.range (S.eNNRealIdentity y₀))) Ω₀).comp f.toRingHom :=
    RingHom.ext fun r => (hf r).symm
  rw [hc, ← Polynomial.eval₂_map, hQ, ← Polynomial.aeval_def, minpoly.aeval]

theorem isIntegralLePow {y : S.ι → Ω} (h : S.subringInProof_3 y) (i : S.ι) :
    IsIntegral (S.detIdentity_2 (S.eNNRealIdentity y)) (y i) ∧
      (minpoly (S.detIdentity_2 (S.eNNRealIdentity y)) (y i)).natDegree ≤ S.d ^ S.n := by
  obtain ⟨Q, isMaximalInProof_12, hNatDegreeLeN_2, hQ⟩ := S.monicLeEval i
  let g : S.R →ₐ[k] S.detIdentity_2 (S.eNNRealIdentity y) := aeval fun j => ⟨S.eNNRealIdentity y j, subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hc : (aeval (S.eNNRealIdentity y) : S.R →ₐ[k] Ω).toRingHom =
      (algebraMap (S.detIdentity_2 (S.eNNRealIdentity y)) Ω).comp g.toRingHom := by
    have : (IsScalarTower.toAlgHom k (S.detIdentity_2 (S.eNNRealIdentity y)) Ω).comp g = aeval (S.eNNRealIdentity y) :=
      MvPolynomial.algHom_ext fun j => by simp [g]
    rw [← this]; rfl
  have h0 : Polynomial.aeval (y i) (Q.map g.toRingHom) = 0 := by
    have h1 := h hQ
    rw [colLeSpan, RingHom.mem_ker, aevalEqEval_48, hc, ← Polynomial.eval₂_map] at h1
    rw [Polynomial.aeval_def]; exact h1
  have hmonImpl : (Q.map g.toRingHom).Monic := isMaximalInProof_12.map _
  refine ⟨⟨_, hmonImpl, by rwa [Polynomial.aeval_def] at h0⟩, ?_⟩
  have h2 := Polynomial.natDegree_le_natDegree (minpoly.min (S.detIdentity_2 (S.eNNRealIdentity y)) (y i) hmonImpl h0)
  rw [isMaximalInProof_12.natDegree_map] at h2
  exact h2.trans hNatDegreeLeN_2

theorem powLtP_5 (hS : S.lamInProof) (p : ℕ) (hp : p.Prime) (hpk : (p : k) = 0) : S.d ^ S.n < p := by
  obtain ⟨Ω₀, _, _, y₀, hg, htop⟩ := S.appIdentity_2
  have hT := hS p hp hpk Ω₀ y₀ hg
  have hint : ∀ x ∈ Set.range (fun j => y₀ (.inr j)),
      IsIntegral (adjoin k (Set.range fun i => y₀ (.inl i))) x := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨χ, hχ, hTrivSqZeroExt⟩ := S.integral j
    let g : MvPolynomial (Fin S.n) k →ₐ[k] adjoin k (Set.range fun i => y₀ (.inl i)) :=
      aeval fun i => ⟨y₀ (.inl i), subset_adjoin _ _ ⟨i, rfl⟩⟩
    have hc : (aeval y₀ : S.R →ₐ[k] Ω₀).toRingHom.comp (rename Sum.inl : _ →ₐ[k] S.R).toRingHom =
        (algebraMap (adjoin k (Set.range fun i => y₀ (.inl i))) Ω₀).comp g.toRingHom := by
      have : (IsScalarTower.toAlgHom k (adjoin k (Set.range fun i => y₀ (.inl i))) Ω₀).comp g =
          (aeval y₀ : S.R →ₐ[k] Ω₀).comp (rename Sum.inl) :=
        MvPolynomial.algHom_ext fun i => by simp [g]
      exact RingHom.ext fun r => (DFunLike.congr_fun this r).symm
    have h0 : χ.eval₂ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom (X (Sum.inr j)) ∈ colLeSpan k y₀ := by
      rw [hg]; exact hTrivSqZeroExt
    rw [colLeSpan, RingHom.mem_ker] at h0
    have key := Polynomial.hom_eval₂ χ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom
      (aeval y₀ : S.R →ₐ[k] Ω₀).toRingHom (X (Sum.inr j))
    have hx : (aeval y₀ : S.R →ₐ[k] Ω₀).toRingHom (X (Sum.inr j)) = y₀ (.inr j) := aeval_X _ _
    rw [hc, hx] at key
    refine ⟨χ.map g.toRingHom, hχ.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← key]
    exact h0
  have hfd : FiniteDimensional (adjoin k (Set.range fun i => y₀ (.inl i)))
      (adjoin (adjoin k (Set.range fun i => y₀ (.inl i))) (Set.range fun j => y₀ (.inr j))) :=
    finiteDimensional_adjoin hint
  have hAdjoinGtInl : adjoin (adjoin k (Set.range fun i => y₀ (.inl i)))
      (Set.range fun j => y₀ (.inr j)) = ⊤ := by
    rw [eq_top_iff]
    have hle : S.detIdentity_2 y₀ ≤ (adjoin (adjoin k (Set.range fun i => y₀ (.inl i)))
        (Set.range fun j => y₀ (.inr j))).restrictScalars k := by
      rw [detIdentity_2, adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      rcases j with i | j
      · exact IntermediateField.algebraMap_mem _
          (⟨y₀ (.inl i), subset_adjoin _ _ ⟨i, rfl⟩⟩ : adjoin k (Set.range fun i => y₀ (.inl i)))
      · rw [SetLike.mem_coe, mem_restrictScalars]; exact subset_adjoin _ _ ⟨j, rfl⟩
    intro x _
    have hx : x ∈ S.detIdentity_2 y₀ := by rw [htop]; trivial
    exact hle hx
  have hpos := Module.finrank_pos (R := adjoin k (Set.range fun i => y₀ (.inl i)))
    (M := adjoin (adjoin k (Set.range fun i => y₀ (.inl i))) (Set.range fun j => y₀ (.inr j)))
  rw [hAdjoinGtInl, IntermediateField.finrank_top', ← relfinrank_top_right, ← htop] at hpos
  calc S.d ^ S.n ≤ (adjoin k (Set.range fun i => y₀ (.inl i))).relfinrank (S.detIdentity_2 y₀) * S.d ^ S.n :=
        Nat.le_mul_of_pos_left _ hpos
    _ < p := hT

theorem isSeparableDetIdentity (hS : S.lamInProof) {y : S.ι → Ω} (h : S.subringInProof_3 y) (i : S.ι) :
    IsSeparable (S.detIdentity_2 (S.eNNRealIdentity y)) (y i) := by
  obtain ⟨hint, hdegImpl⟩ := S.isIntegralLePow h i
  have hirr := minpoly.irreducible hint
  have hpos := minpoly.natDegree_pos hint
  have hMinpolyIdentity : (((minpoly (S.detIdentity_2 (S.eNNRealIdentity y)) (y i)).natDegree : ℕ) : S.detIdentity_2 (S.eNNRealIdentity y)) ≠ 0 := by
    intro h0
    have hdvd := (ringChar.spec (S.detIdentity_2 (S.eNNRealIdentity y)) _).1 h0
    have hcp : CharP (S.detIdentity_2 (S.eNNRealIdentity y)) (ringChar (S.detIdentity_2 (S.eNNRealIdentity y))) := ringChar.charP _
    rcases CharP.char_is_prime_or_zero (S.detIdentity_2 (S.eNNRealIdentity y)) (ringChar (S.detIdentity_2 (S.eNNRealIdentity y))) with hp | hp
    · have hpk : ((ringChar (S.detIdentity_2 (S.eNNRealIdentity y)) : ℕ) : k) = 0 := by
        apply (algebraMap k (S.detIdentity_2 (S.eNNRealIdentity y))).injective
        rw [map_natCast, map_zero]; exact ringChar.Nat.cast_ringChar
      have h3 := S.powLtP_5 hS _ hp hpk
      have h4 := Nat.le_of_dvd hpos hdvd
      omega
    · rw [hp, zero_dvd_iff] at hdvd; omega
  unfold IsSeparable
  rw [Polynomial.separable_iff_derivative_ne_zero hirr]
  intro hd
  have h5 := congrArg (fun q => q.coeff ((minpoly (S.detIdentity_2 (S.eNNRealIdentity y)) (y i)).natDegree - 1)) hd
  simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h5
  rw [← Nat.cast_succ, Nat.sub_add_cancel hpos, (minpoly.monic hint).coeff_natDegree, one_mul,
    Nat.succ_eq_add_one, Nat.sub_add_cancel hpos] at h5
  exact hMinpolyIdentity h5

omit [IsAlgClosed k] in
theorem isSeparableInProof_10 {K : Type} [Field K] [Algebra K Ω] (A : IntermediateField k Ω)
    (hA : ∀ a ∈ A, IsSeparable K a) {x : Ω} (hx : IsSeparable A x) : IsSeparable K x := by
  let φ : A →+* separableClosure K Ω := (algebraMap A Ω).codRestrict (separableClosure K Ω)
    (fun a => mem_separableClosure_iff.2 (hA a a.2))
  have h0 : Polynomial.aeval x ((minpoly A x).map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap (separableClosure K Ω) Ω).comp φ = algebraMap A Ω :=
      RingHom.ext fun _ => rfl
    rw [hc, ← Polynomial.aeval_def, minpoly.aeval]
  have hE : IsSeparable (separableClosure K Ω) x :=
    (Polynomial.Separable.map hx (f := φ)).of_dvd (minpoly.dvd _ x h0)
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable K hE

include hS
theorem isSeparableLePow {y : S.ι → Ω} (h : S.subringInProof_3 y) (l : ℕ) (i) : IsSeparable (S.detIdentity_2 (S.eNNRealIdentity^[l] y)) (y i) ∧
    (minpoly (S.detIdentity_2 (S.eNNRealIdentity y)) (y i)).natDegree ≤ S.d ^ S.n := by
  refine ⟨?_, (S.isIntegralLePow h i).2⟩
  induction l generalizing y i with
  | zero =>
    show IsSeparable (S.detIdentity_2 y) (y i)
    exact isSeparable_algebraMap (⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : S.detIdentity_2 y)
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    refine isSeparableInProof_10 (S.detIdentity_2 (S.eNNRealIdentity y)) (fun a ha => ?_) (S.isSeparableDetIdentity hS h i)
    have hle : S.detIdentity_2 (S.eNNRealIdentity y) ≤
        (separableClosure (S.detIdentity_2 (S.eNNRealIdentity^[l] (S.eNNRealIdentity y))) Ω).restrictScalars k := by
      rw [detIdentity_2, adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact mem_separableClosure_iff.2 (ih h.eNNRealIdentity j)
    exact mem_separableClosure_iff.1 (hle ha)
omit [IsAlgClosed k] hS in
theorem powIdentity_875 {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω') (y : S.ι → Ω) (l : ℕ) :
    S.eNNRealIdentity^[l] (φ ∘ y) = φ ∘ S.eNNRealIdentity^[l] y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext i
    exact DFunLike.congr_fun (MvPolynomial.comp_aeval y φ).symm (S.F i)

omit [IsAlgClosed k] hS in
theorem detIdentityBound_19 (y : S.ι → Ω) (l : ℕ) : S.detIdentity_2 (S.eNNRealIdentity^[l] y) ≤ S.detIdentity_2 y := by
  induction l generalizing y with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    refine (ih (S.eNNRealIdentity y)).trans ?_
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hm : S.eNNRealIdentity y i ∈ Algebra.adjoin k (Set.range y) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨S.F i, rfl⟩
    exact IntermediateField.algebra_adjoin_le_adjoin k _ hm

theorem ncardEqFinrank [IsAlgClosed Ω] {y : S.ι → Ω} (h : S.subringInProof_3 y) (l : ℕ) :
    {y' | colLeSpan k y' = colLeSpan k y ∧ S.eNNRealIdentity^[l] y' = S.eNNRealIdentity^[l] y}.ncard = (S.detIdentity_2 (S.eNNRealIdentity^[l] y)).relfinrank (S.detIdentity_2 y) := by
  classical
  have hK := S.detIdentityBound_19 y l
  set K := S.detIdentity_2 (S.eNNRealIdentity^[l] y) with hLogIdentity_4
  have hsep : ∀ i, IsSeparable K (y i) := fun i => (S.isSeparableLePow hS h l i).1
  have key := ValuationHeightToolkit.D.ncardEqFinrank (k := K) (Ω := Ω) y hsep
  have hsetImpl : {y' | colLeSpan k y' = colLeSpan k y ∧ S.eNNRealIdentity^[l] y' = S.eNNRealIdentity^[l] y} =
      {y' | ∃ τ : Ω ≃ₐ[K] Ω, y' = τ ∘ y} := by
    ext y'
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨τ, hτ⟩ := ValuationHeightToolkit.D.subgroupEquiv_2 h1.symm
      have e : (⇑(τ : Ω →ₐ[k] Ω) ∘ y) = y' := hτ
      have h3 := S.powIdentity_875 (τ : Ω →ₐ[k] Ω) y l
      rw [e, h2] at h3
      have hz : ∀ i, τ (S.eNNRealIdentity^[l] y i) = S.eNNRealIdentity^[l] y i := fun i => (congrFun h3 i).symm
      let M : IntermediateField k Ω :=
        (AlgHom.equalizer (τ : Ω →ₐ[k] Ω) (AlgHom.id k Ω)).toIntermediateField
          (fun x hx => by
            have hx' : τ x = x := hx
            show τ x⁻¹ = x⁻¹
            rw [map_inv₀, hx'])
      have hKM : K ≤ M := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro _ ⟨i, rfl⟩
        exact hz i
      refine ⟨{ τ with commutes' := fun c => hKM c.2 }, ?_⟩
      rw [← hτ]
      rfl
    · rintro ⟨τ, rfl⟩
      let hMap_312 : Ω →ₐ[k] Ω := ((τ.restrictScalars k : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω)
      have ev : ∀ P : S.R, aeval (⇑hMap_312 ∘ y) P = hMap_312 (aeval y P) := fun P =>
        DFunLike.congr_fun (MvPolynomial.comp_aeval y hMap_312).symm P
      refine ⟨?_, ?_⟩
      · ext P
        change aeval (⇑hMap_312 ∘ y) P = 0 ↔ aeval y P = 0
        rw [ev]
        exact map_eq_zero_iff hMap_312 (RingHom.injective (hMap_312 : Ω →+* Ω))
      · change S.eNNRealIdentity^[l] (⇑hMap_312 ∘ y) = S.eNNRealIdentity^[l] y
        rw [S.powIdentity_875 hMap_312 y l]
        funext i
        exact τ.commutes ⟨S.eNNRealIdentity^[l] y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  rw [hsetImpl, key, IntermediateField.relfinrank_eq_finrank_of_le hK,
    ← IntermediateField.extendScalars_adjoin (S := Set.range y) hK]
  rfl
theorem powLtP_2 (p : ℕ) (hp : p.Prime) (h0 : (p : k) = 0) : S.d ^ S.n < p := by
  obtain ⟨Ω', _, _, y, hy, -⟩ := S.appIdentity_2
  have ht := hS p hp h0 Ω' y hy
  set A := adjoin k (Set.range fun i => y (.inl i)) with hA
  have hle : A ≤ S.detIdentity_2 y :=
    adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact subset_adjoin _ _ ⟨_, rfl⟩)
  have heq : extendScalars hle = adjoin A (Set.range fun j => y (.inr j)) := by
    apply restrictScalars_injective k
    rw [extendScalars_restrictScalars, adjoin_adjoin_left, TwoLeIdealMvPolynomialTrdegData.detIdentity_2]
    congr 1
    ext x
    simp [Sum.exists]
  have hint : ∀ x ∈ Set.range (fun j => y (.inr j)), IsIntegral A x := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨χ, hχ, hmem⟩ := S.integral j
    rw [← hy] at hmem
    let φ : MvPolynomial (Fin S.n) k →+* A :=
      (aeval fun i => (⟨y (.inl i), subset_adjoin _ _ ⟨i, rfl⟩⟩ : A)).toRingHom
    refine ⟨χ.map φ, hχ.map φ, ?_⟩
    have h1 : (aeval y : S.R →ₐ[k] Ω').toRingHom
        (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 :=
      RingHom.mem_ker.1 hmem
    rw [Polynomial.hom_eval₂] at h1
    rw [Polynomial.eval₂_map]
    convert h1 using 2
    · apply MvPolynomial.ringHom_ext
      · intro r
        simp [φ]
      · intro i
        simp [φ]
    · simp
  have : FiniteDimensional A (extendScalars hle) := by
    rw [heq]
    exact finiteDimensional_adjoin hint
  have hpos : 0 < A.relfinrank (S.detIdentity_2 y) := by
    rw [relfinrank_eq_finrank_of_le hle]
    exact Module.finrank_pos
  calc S.d ^ S.n ≤ A.relfinrank (S.detIdentity_2 y) * S.d ^ S.n := Nat.le_mul_of_pos_left _ hpos
    _ < p := ht

theorem minpolyBound_5 {K : IntermediateField k Ω} (E : IntermediateField k Ω)
    (G : IntermediateField K Ω) (hle : ∀ a ∈ E, a ∈ G) {x : Ω} (hx : IsIntegral E x) :
    (minpoly G x).natDegree ≤ (minpoly E x).natDegree := by
  let f : E →+* G :=
    { toFun := fun a => ⟨a, hle a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hm := minpoly.monic hx
  have hf : (algebraMap G Ω).comp f = algebraMap E Ω := RingHom.ext fun _ => rfl
  have hq : Polynomial.aeval x ((minpoly E x).map f) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hf]
    exact minpoly.aeval E x
  have hSubalgebraEqLeTrans : IsIntegral G x := ⟨_, hm.map f, hq⟩
  calc (minpoly G x).natDegree ≤ ((minpoly E x).map f).natDegree :=
        Polynomial.Monic.natDegree_le_of_dvd (minpoly.monic hSubalgebraEqLeTrans) (hm.map f).ne_zero
          (minpoly.dvd G x hq)
    _ = (minpoly E x).natDegree := hm.natDegree_map f

theorem powIdentity_548 (σ : Ω →ₐ[k] Ω) (y : S.ι → Ω) (j : ℕ) :
    S.eNNRealIdentity^[j] (fun a => σ (y a)) = fun a => σ (S.eNNRealIdentity^[j] y a) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext a
    show aeval (fun b => σ (S.eNNRealIdentity^[j] y b)) (S.F a) = σ (aeval (S.eNNRealIdentity^[j] y) (S.F a))
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem subringIdentity_35 [IsAlgClosed Ω] (j : ℕ) {z w : S.ι → Ω} (hw : S.subringInProof_3 w)
    (hwz : S.eNNRealIdentity^[j] w = z) (i : S.ι) {x : Ω}
    (hx : Polynomial.aeval x (minpoly (S.detIdentity_2 z) (w i)) = 0) :
    ∃ w', S.subringInProof_3 w' ∧ S.eNNRealIdentity^[j] w' = z ∧ w' i = x := by
  have hsep := (S.isSeparableLePow hS hw j i).1
  rw [hwz] at hsep
  have hint := hsep.isIntegral
  have hminImpl : minpoly (S.detIdentity_2 z) x = minpoly (S.detIdentity_2 z) (w i) :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hx (minpoly.monic hint)).symm
  have key : ∀ (a : Ω) (P : MvPolynomial Unit (S.detIdentity_2 z)), aeval (fun _ => a) P =
      Polynomial.aeval a (aeval (fun _ => (Polynomial.X : Polynomial (S.detIdentity_2 z))) P) := by
    intro a P
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp
  have hidl : colLeSpan (S.detIdentity_2 z) (fun _ : Unit => w i) = colLeSpan (S.detIdentity_2 z) (fun _ : Unit => x) := by
    ext P
    simp only [colLeSpan, RingHom.mem_ker]
    rw [key, key, ← minpoly.dvd_iff, ← minpoly.dvd_iff, hminImpl]
  obtain ⟨τ, hτ⟩ := ValuationHeightToolkit.D.subgroupEquiv_2 hidl
  let σ : Ω →ₐ[k] Ω := τ.toAlgHom.restrictScalars k
  refine ⟨fun a => σ (w a), ?_, ?_, congrFun hτ ()⟩
  · intro P hP
    have h1 : aeval w P = 0 := RingHom.mem_ker.1 (hw hP)
    show aeval (fun a => σ (w a)) P = 0
    rw [← MvPolynomial.comp_aeval, AlgHom.comp_apply, h1, map_zero]
  · rw [S.powIdentity_548 hS σ w j, hwz]
    funext a
    exact τ.commutes ⟨z a, subset_adjoin _ _ ⟨a, rfl⟩⟩

theorem gMembership_37 [IsAlgClosed Ω] {z : S.ι → Ω} (j : ℕ) :
    ∃ G : IntermediateField (S.detIdentity_2 z) Ω, FiniteDimensional (S.detIdentity_2 z) G ∧
      IsGalois (S.detIdentity_2 z) G ∧ ((Module.finrank (S.detIdentity_2 z) G : ℕ) : S.detIdentity_2 z) ≠ 0 ∧
        ∀ w, S.subringInProof_3 w → S.eNNRealIdentity^[j] w = z → ∀ i, w i ∈ G := by
  induction j with
  | zero =>
    refine ⟨⊥, inferInstance, inferInstance, by simp, ?_⟩
    intro w _ hwz i
    have hWEqSubtype_2 : w = z := hwz
    exact IntermediateField.mem_bot.2
      ⟨⟨w i, by rw [hWEqSubtype_2]; exact subset_adjoin _ _ ⟨i, rfl⟩⟩, rfl⟩
  | succ j ih =>
    obtain ⟨G, hfin, hMem_20, hdegImpl, hmem⟩ := ih
    have := hfin
    have := hMem_20
    have hT := S.sMembership (j + 1) z
    set s : Set Ω := ⋃ w ∈ {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j + 1] y = z}, Set.range w with hs
    have hsfImpl : s.Finite := hT.biUnion fun w _ => Set.finite_range w
    have hsmImpl : ∀ x, x ∈ s ↔ ∃ w, (S.subringInProof_3 w ∧ S.eNNRealIdentity^[j + 1] w = z) ∧ ∃ i, w i = x := by
      intro x
      simp [hs]
    have hsep : ∀ x ∈ s, IsSeparable (S.detIdentity_2 z) x := by
      intro x hx
      obtain ⟨w, ⟨hw, hwz⟩, i, rfl⟩ := (hsmImpl x).1 hx
      have := (S.isSeparableLePow hS hw (j + 1) i).1
      rwa [hwz] at this
    set P : Polynomial (S.detIdentity_2 z) := ∏ x ∈ hsfImpl.toFinset, minpoly (S.detIdentity_2 z) x with hPdef
    have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun x hx =>
      minpoly.ne_zero (hsep x (hsfImpl.mem_toFinset.1 hx)).isIntegral
    set H := adjoin (S.detIdentity_2 z) (P.rootSet Ω) with hH
    have : Polynomial.IsSplittingField (S.detIdentity_2 z) H P :=
      adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
    have : FiniteDimensional (S.detIdentity_2 z) H := Polynomial.IsSplittingField.finiteDimensional H P
    have oneLeExpExp : ∀ y ∈ P.rootSet Ω, ∃ x ∈ s, Polynomial.aeval y (minpoly (S.detIdentity_2 z) x) = 0 := by
      intro y hy
      rw [Polynomial.mem_rootSet, hPdef, map_prod] at hy
      obtain ⟨x, hx, h⟩ := Finset.prod_eq_zero_iff.1 hy.2
      exact ⟨x, hsfImpl.mem_toFinset.1 hx, h⟩
    have : Algebra.IsSeparable (S.detIdentity_2 z) H :=
      (isSeparable_adjoin_iff_isSeparable (S.detIdentity_2 z) _).2 fun y hy => by
        obtain ⟨x, hx, hyx⟩ := oneLeExpExp y hy
        have hi := (hsep x hx).isIntegral
        have : minpoly (S.detIdentity_2 z) y = minpoly (S.detIdentity_2 z) x :=
          (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) hyx (minpoly.monic hi)).symm
        unfold IsSeparable
        rw [this]
        exact hsep x hx
    have : Normal (S.detIdentity_2 z) H := Normal.of_isSplittingField P
    have : IsGalois (S.detIdentity_2 z) H := ⟨⟩
    have hPrimeDetIdentity : ∀ p : ℕ, p.Prime → (p : S.detIdentity_2 z) = 0 → ∀ x ∈ P.rootSet Ω,
        (minpoly G x).natDegree < p := by
      intro p hp hp0 y hy
      have hpk : (p : k) = 0 := by
        apply (algebraMap k (S.detIdentity_2 z)).injective
        rw [map_natCast, hp0, map_zero]
      obtain ⟨x, hx, hyx⟩ := oneLeExpExp y hy
      obtain ⟨w, ⟨hw, hwz⟩, i, rfl⟩ := (hsmImpl x).1 hx
      obtain ⟨w', hw', hWEqSubtype_2, rfl⟩ := S.subringIdentity_35 hS (j + 1) hw hwz i hyx
      have happ : S.subringInProof_3 (S.eNNRealIdentity w') := hw'.eNNRealIdentity
      have hE : ∀ a ∈ S.detIdentity_2 (S.eNNRealIdentity w'), a ∈ G := by
        intro a ha
        refine (adjoin_le_iff.2 ?_ : S.detIdentity_2 (S.eNNRealIdentity w') ≤ G.restrictScalars k) ha
        rintro _ ⟨b, rfl⟩
        exact hmem _ happ (by rw [← Function.iterate_succ_apply]; exact hWEqSubtype_2) b
      have hs1 := S.isSeparableLePow hS hw' 1 i
      have hint : IsIntegral (S.detIdentity_2 (S.eNNRealIdentity w')) (w' i) := hs1.1.isIntegral
      calc (minpoly G (w' i)).natDegree
          ≤ (minpoly (S.detIdentity_2 (S.eNNRealIdentity w')) (w' i)).natDegree := S.minpolyBound_5 hS _ G hE hint
        _ ≤ S.d ^ S.n := hs1.2
        _ < p := S.powLtP_2 hS p hp hpk
    refine ⟨G ⊔ H, inferInstance, inferInstance,
      ValuationHeightToolkit.D.finrankNeZero G (G ⊔ H) (P.rootSet Ω) rfl hdegImpl hPrimeDetIdentity, ?_⟩
    intro w hw hwz i
    apply (le_sup_right : H ≤ G ⊔ H)
    apply subset_adjoin
    rw [Polynomial.mem_rootSet]
    refine ⟨hP0, ?_⟩
    rw [hPdef, map_prod]
    exact Finset.prod_eq_zero (hsfImpl.mem_toFinset.2 ((hsmImpl _).2 ⟨w, ⟨hw, hwz⟩, i, rfl⟩))
      (minpoly.aeval _ _)


theorem detIdentityLeM [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.subringInProof_3 z) : ∃ (M : IntermediateField k Ω) (h : S.detIdentity_2 z ≤ M),
    IsGalois (S.detIdentity_2 z) (extendScalars h) ∧ (((S.detIdentity_2 z).relfinrank M : ℕ) : k) ≠ 0 ∧
      ∀ w, S.subringInProof_3 w → S.eNNRealIdentity^[l] w = z → S.detIdentity_2 w ≤ M := by
  obtain ⟨G, hfin, hMem_20, hdegImpl, hmem⟩ := S.gMembership_37 hS (z := z) l
  have h : S.detIdentity_2 z ≤ G.restrictScalars k := fun a ha => G.algebraMap_mem ⟨a, ha⟩
  have he : extendScalars h = G :=
    restrictScalars_injective k (extendScalars_restrictScalars h)
  refine ⟨G.restrictScalars k, h, by rw [he]; exact hMem_20, ?_, ?_⟩
  · rw [relfinrank_eq_finrank_of_le h, he]
    intro h0
    apply hdegImpl
    rw [← map_natCast (algebraMap k (S.detIdentity_2 z)), h0, map_zero]
  · intro w hw hwz
    exact adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hmem w hw hwz i)
theorem detIdentityBound_33 (y : S.ι → Ω) : S.detIdentity_2 (S.eNNRealIdentity y) ≤ S.detIdentity_2 y := by
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨i, rfl⟩
  have hm : aeval y (S.F i) ∈ Algebra.adjoin k (Set.range y) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨S.F i, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin k _ hm
theorem subringIffGeneralPosition (l : ℕ) {y : S.ι → Ω} (h : S.subringInProof_3 y) :
    S.subringInProof_3 (S.eNNRealIdentity^[l] y) ∧ (S.GeneralPositionImpl (S.eNNRealIdentity^[l] y) ↔ S.GeneralPositionImpl y) := by
  induction l generalizing y with
  | zero => exact ⟨h, Iff.rfl⟩
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2⟩ := ih h.eNNRealIdentity
    exact ⟨h1, h2.trans (S.generalPositionIff h)⟩
theorem detIdentityEqPow_5 (l : ℕ) {y : S.ι → Ω} (h : S.GeneralPositionImpl y) :
    S.detIdentity_2 (S.eNNRealIdentity^[l] y) ≤ S.detIdentity_2 y ∧
      (S.detIdentity_2 (S.eNNRealIdentity^[l] y)).relfinrank (S.detIdentity_2 y) = S.d ^ (l * S.n) := by
  induction l generalizing y with
  | zero => simp [IntermediateField.relfinrank_self]
  | succ l ih =>
    have hon : S.subringInProof_3 y := le_of_eq (show colLeSpan k y = S.I from h).symm
    have hg : S.GeneralPositionImpl (S.eNNRealIdentity y) := (S.generalPositionIff hon).mpr h
    obtain ⟨h1, h2⟩ := ih hg
    have h3 := S.detIdentityBound_33 hS y
    rw [Function.iterate_succ_apply]
    refine ⟨h1.trans h3, ?_⟩
    rw [← IntermediateField.relfinrank_mul_relfinrank h1 h3, h2, S.detIdentityEqPow h]
    ring
theorem subringEqZ [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.subringInProof_3 z) :
    ∃ y, S.subringInProof_3 y ∧ S.eNNRealIdentity^[l] y = z := by
  induction l generalizing z with
  | zero => exact ⟨z, hz, rfl⟩
  | succ l ih =>
    obtain ⟨w, hw, rfl⟩ := S.gEqInl hz
    obtain ⟨y, hy, rfl⟩ := ih hw
    exact ⟨y, hy, Function.iterate_succ_apply' _ _ _⟩
theorem subringEqPow_3 [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.GeneralPositionImpl z) :
    {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[l] y = z}.ncard = S.d ^ (l * S.n) := by
  obtain ⟨y, hy, rfl⟩ := S.subringEqZ hS l (le_of_eq (show colLeSpan k z = S.I from hz).symm)
  have hg : S.GeneralPositionImpl y := (S.subringIffGeneralPosition hS l hy).2.mp hz
  have hsetImpl : {y' | S.subringInProof_3 y' ∧ S.eNNRealIdentity^[l] y' = S.eNNRealIdentity^[l] y} =
      {y' | colLeSpan k y' = colLeSpan k y ∧ S.eNNRealIdentity^[l] y' = S.eNNRealIdentity^[l] y} := by
    ext y'
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      have hz' : S.GeneralPositionImpl (S.eNNRealIdentity^[l] y') := by rw [h2]; exact hz
      have hg' : S.GeneralPositionImpl y' := (S.subringIffGeneralPosition hS l h1).2.mp hz'
      exact (show colLeSpan k y' = S.I from hg').trans (show colLeSpan k y = S.I from hg).symm
    · rintro ⟨h1, h2⟩
      exact ⟨le_of_eq (h1.trans (show colLeSpan k y = S.I from hg)).symm, h2⟩
  rw [hsetImpl, S.ncardEqFinrank hS hy l, (S.detIdentityEqPow_5 hS l hg).2]
omit hS in
theorem valuationIff_52 {K : Type} [Field K] (O : ValuationSubring K) (a : K) :
    O.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ O := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have ha' : a⁻¹ ≠ 0 := inv_ne_zero ha
    simp only [ha, false_or]
    rw [← O.valuation_le_one_iff a⁻¹, not_le, O.valuation.one_lt_val_iff ha', inv_inv]
omit hS in
theorem valuationIff_97 {K L : Type} [Field K] [Field L] (f : K →+* L) {O₁ : ValuationSubring K}
    {O₂ : ValuationSubring L} (hO : O₂.comap f = O₁) (a : K) :
    O₂.valuation (f a) < 1 ↔ O₁.valuation a < 1 := by
  have hm : ∀ b, f b ∈ O₂ ↔ b ∈ O₁ := fun b => by rw [← hO]; rfl
  rw [valuationIff_52, valuationIff_52, ← map_inv₀, hm, map_eq_zero_iff f f.injective]
omit hS in
theorem aevalIdentity_901 {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) (y : S.ι → Ω₁) (P : S.R) : aeval (f ∘ y) P = f (aeval y P) := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
omit hS in
theorem ringHomMemKerEq_6 {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) (y : S.ι → Ω₁) : colLeSpan k (f ∘ y) = colLeSpan k y := by
  ext P
  simp only [colLeSpan, RingHom.mem_ker]
  rw [S.aevalIdentity_901 f y P]
  exact map_eq_zero_iff f f.toRingHom.injective
omit hS in
theorem powIdentity_1009 {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) (l : ℕ) (y : S.ι → Ω₁) : S.eNNRealIdentity^[l] (f ∘ y) = f ∘ S.eNNRealIdentity^[l] y := by
  have h1 : ∀ y : S.ι → Ω₁, S.eNNRealIdentity (f ∘ y) = f ∘ S.eNNRealIdentity y := fun y => by
    funext i; exact S.aevalIdentity_901 f y (S.F i)
  induction l generalizing y with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1, ih]
omit hS in
theorem commutesAevalIdentity {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) {O₁ : ValuationSubring Ω₁} {O₂ : ValuationSubring Ω₂}
    (hO : O₂.comap f.toRingHom = O₁) {y : S.ι → Ω₁} {D : Ideal S.R} (h : OverValuationCondition O₁ y D) :
    OverValuationCondition O₂ (f ∘ y) D := by
  have hm : ∀ b, f b ∈ O₂ ↔ b ∈ O₁ := fun b => by rw [← hO]; rfl
  refine ⟨fun c => ?_, fun i => (hm _).2 (h.2.1 i), fun P => ?_⟩
  · rw [← f.commutes]; exact (hm _).2 (h.1 c)
  · rw [h.2.2 P, S.aevalIdentity_901 f y P]
    exact (valuationIff_97 f.toRingHom hO _).symm
omit hS in
theorem generalPosition_9 (l : ℕ) {y : S.ι → Ω} (hy : S.GeneralPositionImpl y) : S.GeneralPositionImpl (S.eNNRealIdentity^[l] y) := by
  induction l generalizing y with
  | zero => exact hy
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    exact ih ((S.generalPositionIff hy.ge).2 hy)
theorem ncardIdentity_5 {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [IsAlgClosed Ω₁] [Field Ω₂]
    [Algebra k Ω₂] [IsAlgClosed Ω₂] (f : Ω₁ →ₐ[k] Ω₂) {O₁ : ValuationSubring Ω₁}
    {O₂ : ValuationSubring Ω₂} (hO : O₂.comap f.toRingHom = O₁) (l : ℕ) {y : S.ι → Ω₁}
    (hy : S.GeneralPositionImpl y) : (S.isOpenMemTarget O₂ l (f ∘ y)).ncard = (S.isOpenMemTarget O₁ l y).ncard := by
  have hinj : Function.Injective fun y' : S.ι → Ω₁ => (f ∘ y' : S.ι → Ω₂) :=
    fun a b hab => funext fun i => f.toRingHom.injective (congrFun hab i)
  have hz : S.GeneralPositionImpl (S.eNNRealIdentity^[l] y) := S.generalPosition_9 l hy
  have hz' : S.GeneralPositionImpl (f ∘ S.eNNRealIdentity^[l] y) := (S.ringHomMemKerEq_6 f _).trans hz
  have c₁ := S.subringEqPow_3 hS l hz
  have c₂ := S.subringEqPow_3 hS l hz'
  have hsub : (fun y' : S.ι → Ω₁ => (f ∘ y' : S.ι → Ω₂)) ''
      {y' | S.subringInProof_3 y' ∧ S.eNNRealIdentity^[l] y' = S.eNNRealIdentity^[l] y} ⊆
        {y' | S.subringInProof_3 y' ∧ S.eNNRealIdentity^[l] y' = f ∘ S.eNNRealIdentity^[l] y} := by
    rintro _ ⟨y', ⟨h1, h2⟩, rfl⟩
    exact ⟨by unfold subringInProof_3; rw [S.ringHomMemKerEq_6]; exact h1, by rw [S.powIdentity_1009, h2]⟩
  have hSMembershipIdentity := S.sMembership l (f ∘ S.eNNRealIdentity^[l] y)
  have heq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [Set.ncard_image_of_injective _ hinj, c₁, c₂]) hSMembershipIdentity
  have valuationAlgebraMap_5 : S.isOpenMemTarget O₂ l (f ∘ y) =
      (fun y' : S.ι → Ω₁ => (f ∘ y' : S.ι → Ω₂)) '' S.isOpenMemTarget O₁ l y := by
    ext w
    constructor
    · rintro ⟨w1Impl, w2Impl, submoduleExpSym⟩
      have : w ∈ {y' | S.subringInProof_3 y' ∧ S.eNNRealIdentity^[l] y' = f ∘ S.eNNRealIdentity^[l] y} :=
        ⟨w1Impl, by rw [w2Impl, S.powIdentity_1009]⟩
      rw [← heq] at this
      obtain ⟨y', ⟨h1, h2⟩, rfl⟩ := this
      refine ⟨y', ⟨h1, h2, fun i => ?_⟩, rfl⟩
      have := submoduleExpSym i
      simp only [Function.comp_apply] at this
      rw [← map_sub] at this
      exact (valuationIff_97 f.toRingHom hO _).1 this
    · rintro ⟨y', ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨by unfold subringInProof_3; rw [S.ringHomMemKerEq_6]; exact h1,
        by rw [S.powIdentity_1009, S.powIdentity_1009, h2], fun i => ?_⟩
      simp only [Function.comp_apply]
      rw [← map_sub]
      exact (valuationIff_97 f.toRingHom hO _).2 (h3 i)
  rw [valuationAlgebraMap_5, Set.ncard_image_of_injective _ hinj]
omit hS in
theorem aevalMemT_2 {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] (T : Subalgebra k Ω₁)
    (w : S.ι → Ω₁) (hw : ∀ i, w i ∈ T) (P : S.R) : aeval w P ∈ T := by
  induction P using MvPolynomial.induction_on
  next c => simp
  next p q hp hq => simpa using T.add_mem hp hq
  next p i hp => simpa using T.mul_mem hp (hw i)
omit hS in
theorem powMemT_2 {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] (T : Subalgebra k Ω₁) (l : ℕ)
    (w : S.ι → Ω₁) (hw : ∀ i, w i ∈ T) (i : S.ι) : S.eNNRealIdentity^[l] w i ∈ T := by
  induction l generalizing w with
  | zero => exact hw i
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ fun j => S.aevalMemT_2 T w hw (S.F j)
omit hS in
theorem oMembership_52 {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] (O : ValuationSubring Ω₁)
    (hO : Over k O) (l : ℕ) {w : S.ι → Ω₁} (hw : S.subringInProof_3 w) (h : ∀ i, S.eNNRealIdentity^[l] w i ∈ O) (i : S.ι) :
    w i ∈ O := by
  let T : Subalgebra k Ω₁ := { O.toSubring with algebraMap_mem' := hO }
  induction l generalizing w i with
  | zero => exact h i
  | succ l ih =>
    have h1 : ∀ j, S.eNNRealIdentity w j ∈ O := fun j =>
      ih (w := S.eNNRealIdentity w) (i := j) hw.eNNRealIdentity (by simpa [Function.iterate_succ_apply] using h)
    refine (ValuationHeightToolkit.D.isIntegralIffMonic _ _).1 (S.isIntegralAdjoin_6 hw i) O fun a ha => ?_
    have hle : Algebra.adjoin k (Set.range (S.eNNRealIdentity w)) ≤ T :=
      Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact h1 j)
    exact hle ha
theorem ncardBound_14 {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] [IsAlgClosed Ω₁] (l : ℕ)
    {y : S.ι → Ω₁} (hy : S.GeneralPositionImpl y) {D : Ideal S.R} {O O' : ValuationSubring Ω₁} (hO : OverValuationCondition O y D)
    (hO' : OverValuationCondition O' y D) : (S.isOpenMemTarget O' l y).ncard ≤ (S.isOpenMemTarget O l y).ncard := by
  classical
  let CardMonoCondition : Subalgebra k Ω₁ := (aeval y : S.R →ₐ[k] Ω₁).range
  let R : Subring Ω₁ := CardMonoCondition.toSubring
  have hyR : ∀ i, y i ∈ CardMonoCondition := fun i => ⟨X i, by simp⟩
  have : IsIntegrallyClosed R := by
    have := S.normal
    have e : (S.R ⧸ S.I) ≃+* (aeval y : S.R →ₐ[k] Ω₁).toRingHom.range :=
      (Ideal.quotEquivOfEq (show S.I = RingHom.ker (aeval y : S.R →ₐ[k] Ω₁) from hy.symm)).trans
        (RingHom.quotientKerEquivRange _)
    have := IsIntegrallyClosed.of_equiv e
    exact this
  have hAintInProof : ∀ (V : ValuationSubring Ω₁), OverValuationCondition V y D → ∀ b ∈ CardMonoCondition, b ∈ V := by
    intro V hV b hb
    obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hb
    exact S.aevalMemT_2 ({ V.toSubring with algebraMap_mem' := hV.1 } : Subalgebra k Ω₁)
      y hV.2.1 P
  let A := integralClosure R Ω₁
  have hstrictImpl : ∀ (V : ValuationSubring Ω₁), OverValuationCondition V y D → ∀ a : A, (a : Ω₁) ∈ V := by
    intro V hV a
    exact (ValuationHeightToolkit.D.isIntegralIffMonic CardMonoCondition a).1 a.2 V (hAintInProof V hV)
  obtain ⟨K, _, _, ρ, -, -, kInProof, hTsupportEqBallSubsetBall⟩ := ValuationHeightToolkit.D.existsPresheafStalk O hO.1
  have := hTsupportEqBallSubsetBall ‹_›
  obtain ⟨K', _, _, ρ', -, -, hCoeffNeHX, -⟩ := ValuationHeightToolkit.D.existsPresheafStalk O' hO'.1
  let ι : A →+* O :=
    { toFun := fun a => ⟨a, hstrictImpl O hO a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ι' : A →+* O' :=
    { toFun := fun a => ⟨a, hstrictImpl O' hO' a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ξ : A →+* K := ρ.comp ι
  let finiteIndexInProof : A →+* K' := ρ'.comp ι'
  have hξ : ∀ a b : A, ξ a = ξ b ↔ O.valuation ((a : Ω₁) - b) < 1 := by
    intro a b
    rw [← sub_eq_zero, ← map_sub]
    exact kInProof (ι (a - b))
  have hAevalIffEval : ∀ a b : A, finiteIndexInProof a = finiteIndexInProof b ↔ O'.valuation ((a : Ω₁) - b) < 1 := by
    intro a b
    rw [← sub_eq_zero, ← map_sub]
    exact hCoeffNeHX (ι' (a - b))
  have hkerImpl : ∀ r : R, ξ (algebraMap R A r) = 0 ↔ finiteIndexInProof (algebraMap R A r) = 0 := by
    intro r
    obtain ⟨P, hP⟩ := (AlgHom.mem_range _).1 r.2
    have e1 := kInProof (ι (algebraMap R A r))
    have e2 := hCoeffNeHX (ι' (algebraMap R A r))
    have c1 := (hO.2.2 P).symm
    have c2 := (hO'.2.2 P)
    rw [hP] at c1 c2
    exact e1.trans (c1.trans (c2.trans e2.symm))
  let Q' : Ideal A := RingHom.ker finiteIndexInProof
  have hQ' : Q'.IsPrime := RingHom.ker_isPrime finiteIndexInProof
  let p : Ideal R := Q'.comap (algebraMap R A)
  let algebraMapInProof_185 : R →+* K := ξ.comp (algebraMap R A)
  have hp : ∀ r, r ∈ p ↔ algebraMapInProof_185 r = 0 := fun r => by
    show finiteIndexInProof (algebraMap R A r) = 0 ↔ _
    exact (hkerImpl r).symm
  let valueNeZero_6 : (R ⧸ p) →+* K := Ideal.Quotient.lift p algebraMapInProof_185 fun r hr => (hp r).1 hr
  let : Algebra (R ⧸ p) K := valueNeZero_6.toAlgebra
  have : FaithfulSMul (R ⧸ p) K := by
    rw [faithfulSMul_iff_algebraMap_injective]
    refine (injective_iff_map_eq_zero valueNeZero_6).2 fun c hc => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hp r).2 hc)
  have : FaithfulSMul (R ⧸ p) (A ⧸ Q') :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Ideal.algebraMap_quotient_injective
  have : Algebra.IsIntegral (R ⧸ p) (A ⧸ Q') := Algebra.IsIntegral.quotient
  have : p.IsPrime := Ideal.IsPrime.comap _
  have : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
  have : IsDomain (A ⧸ Q') := Ideal.Quotient.isDomain Q'
  have : Module.IsTorsionFree (R ⧸ p) (A ⧸ Q') := FaithfulSMul.to_isTorsionFree (R ⧸ p) (A ⧸ Q')
  have : Module.IsTorsionFree (R ⧸ p) K := FaithfulSMul.to_isTorsionFree (R ⧸ p) K
  have : Algebra.IsAlgebraic (R ⧸ p) (A ⧸ Q') := Algebra.IsIntegral.isAlgebraic
  let θ := IsAlgClosed.lift (M := K) (R := R ⧸ p) (S := A ⧸ Q')
  let toRingHomIdeal : A →+* K := θ.toRingHom.comp (Ideal.Quotient.mk Q')
  have h'' : ∀ r : R, ξ (algebraMap R A r) = toRingHomIdeal (algebraMap R A r) := by
    intro r
    have := θ.commutes (Ideal.Quotient.mk p r)
    exact this.symm
  have heq : ∀ a b : A, finiteIndexInProof a = finiteIndexInProof b → toRingHomIdeal a = toRingHomIdeal b := by
    intro a b hab
    show θ (Ideal.Quotient.mk Q' a) = θ (Ideal.Quotient.mk Q' b)
    congr 1
    refine Ideal.Quotient.eq.2 ?_
    show finiteIndexInProof (a - b) = 0
    rw [map_sub, hab, sub_self]
  obtain ⟨τ, hτ⟩ := ValuationHeightToolkit.D.existsIntegralClosure R ξ toRingHomIdeal h''
  let hMap_312 : Ω₁ →ₐ[k] Ω₁ := { τ.toRingHom with
    commutes' := fun c => τ.commutes (⟨algebraMap k Ω₁ c, CardMonoCondition.algebraMap_mem c⟩ : R) }
  have hWittVectorIdentity_8 : ∀ x ∈ CardMonoCondition, τ x = x := fun x hx => τ.commutes (⟨x, hx⟩ : R)
  have hyA : ∀ i, y i ∈ A := fun i => A.algebraMap_mem (⟨y i, hyR i⟩ : R)
  have hint : ∀ y' : S.ι → Ω₁, S.subringInProof_3 y' → S.eNNRealIdentity^[l] y' = S.eNNRealIdentity^[l] y → ∀ i, y' i ∈ A := by
    intro y' hy' h i
    refine (ValuationHeightToolkit.D.isIntegralIffMonic CardMonoCondition (y' i)).2 fun V hV => ?_
    refine S.oMembership_52 V (fun c => hV _ (CardMonoCondition.algebraMap_mem c)) l hy' (fun j => ?_) i
    rw [h]
    exact hV _ (S.powMemT_2 CardMonoCondition l y hyR j)
  have hfin : (S.isOpenMemTarget O l y).Finite :=
    (S.sMembership l (S.eNNRealIdentity^[l] y)).subset fun y' hy' => by exact ⟨hy'.1, hy'.2.1⟩
  refine Set.ncard_le_ncard_of_injOn (fun y' => hMap_312 ∘ y') ?_ ?_ hfin
  · intro y' hy'
    obtain ⟨hdiscInProof_2, hap, hvImpl⟩ := hy'
    have hA := hint y' hdiscInProof_2 hap
    refine ⟨?_, ?_, ?_⟩
    · show S.I ≤ colLeSpan k (hMap_312 ∘ y')
      rw [S.ringHomMemKerEq_6 hMap_312 y']
      exact hdiscInProof_2
    · show S.eNNRealIdentity^[l] (hMap_312 ∘ y') = S.eNNRealIdentity^[l] y
      rw [S.powIdentity_1009 hMap_312 l y', hap]
      funext i
      exact hWittVectorIdentity_8 _ (S.powMemT_2 CardMonoCondition l y hyR i)
    · intro i
      let a : A := ⟨y' i, hA i⟩
      let submoduleSubfield_4 : A := ⟨y i, hyA i⟩
      let bAImpl : A := ⟨τ (y' i), (hA i).map τ.toAlgHom⟩
      have e1 : finiteIndexInProof a = finiteIndexInProof submoduleSubfield_4 := (hAevalIffEval a submoduleSubfield_4).2 (hvImpl i)
      have e2 : toRingHomIdeal a = toRingHomIdeal submoduleSubfield_4 := heq a submoduleSubfield_4 e1
      have e3Impl : toRingHomIdeal a = ξ bAImpl := hτ a bAImpl rfl
      have e4 : toRingHomIdeal submoduleSubfield_4 = ξ submoduleSubfield_4 := hτ submoduleSubfield_4 submoduleSubfield_4 (hWittVectorIdentity_8 _ (hyR i)).symm
      exact (hξ bAImpl submoduleSubfield_4).1 (e3Impl.symm.trans (e2.trans e4))
  · intro a _ b _ hab
    funext i
    exact τ.injective (congrFun hab i)
omit hS in
theorem existsIsAlgClosed_3 (Ω₁ Ω₂ : Type) [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂] :
    ∃ (carrierInProof_26 : Type) (_ : Field carrierInProof_26) (_ : Algebra k carrierInProof_26) (_ : IsAlgClosed carrierInProof_26) (_ : Ω₁ →ₐ[k] carrierInProof_26),
      Nonempty (Ω₂ →ₐ[k] carrierInProof_26) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (TensorProduct k Ω₁ Ω₂)
  let _ : Field (TensorProduct k Ω₁ Ω₂ ⧸ M) := Ideal.Quotient.field M
  let q : TensorProduct k Ω₁ Ω₂ →ₐ[k] TensorProduct k Ω₁ Ω₂ ⧸ M := Ideal.Quotient.mkₐ k M
  let j := (IsScalarTower.toAlgHom k (TensorProduct k Ω₁ Ω₂ ⧸ M)
    (AlgebraicClosure (TensorProduct k Ω₁ Ω₂ ⧸ M))).comp q
  exact ⟨AlgebraicClosure (TensorProduct k Ω₁ Ω₂ ⧸ M), inferInstance, inferInstance, inferInstance,
    j.comp Algebra.TensorProduct.includeLeft, ⟨j.comp Algebra.TensorProduct.includeRight⟩⟩
omit hS in
theorem comapEqO_2 {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] (f : Ω₁ →+* Ω₂)
    (O : ValuationSubring Ω₁) : ∃ O₂ : ValuationSubring Ω₂, O₂.comap f = O := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (f.comp O.subtype)
  refine ⟨A, le_antisymm ?_ fun a ha => hA ⟨a, ha⟩⟩
  intro a ha
  rw [ValuationSubring.mem_comap] at ha
  by_contra hna
  have ha0 : a ≠ 0 := fun e => hna (e ▸ O.zero_mem)
  have hinv : a⁻¹ ∈ O := (O.mem_or_inv_mem a).resolve_left hna
  have hu : IsUnit ((f.comp O.subtype).codRestrict A.toSubring hA ⟨a⁻¹, hinv⟩) := by
    refine IsUnit.of_mul_eq_one (b := ⟨f a, ha⟩) ?_
    apply Subtype.ext
    simp [ha0]
  obtain ⟨b, hb⟩ := (hloc.map_nonunit _ hu).exists_right_inv
  have hb' : a⁻¹ * (b : Ω₁) = 1 := congrArg Subtype.val hb
  rw [inv_mul_eq_one₀ ha0] at hb'
  exact hna (hb' ▸ b.2)
omit hS in
theorem existsIsAlgClosedValuationSubring {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) :
    ∃ (Ω₁ : Type) (_ : Field Ω₁) (_ : Algebra k Ω₁) (_ : IsAlgClosed Ω₁) (y : S.ι → Ω₁)
      (O : ValuationSubring Ω₁), S.GeneralPositionImpl y ∧ OverValuationCondition O y D := by
  obtain ⟨K, _, _, hK, z, hz⟩ := ValuationHeightToolkit.D.valuationIdentity_4 (k := k) S.prime
  obtain ⟨O, hO⟩ := ValuationHeightToolkit.D.isMaximalIffAlgebraMap z h (hz ▸ h')
  exact ⟨K, _, _, hK, z, O, hz, hO⟩
theorem ncardIdentity_4 (l : ℕ) {D : Ideal S.R} {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁]
    [IsAlgClosed Ω₁] [Field Ω₂] [Algebra k Ω₂] [IsAlgClosed Ω₂] {y₁ : S.ι → Ω₁} {y₂ : S.ι → Ω₂}
    {O₁ : ValuationSubring Ω₁} {O₂ : ValuationSubring Ω₂} (h₁ : S.GeneralPositionImpl y₁) (h₂ : S.GeneralPositionImpl y₂)
    (c₁ : OverValuationCondition O₁ y₁ D) (c₂ : OverValuationCondition O₂ y₂ D) :
    (S.isOpenMemTarget O₁ l y₁).ncard = (S.isOpenMemTarget O₂ l y₂).ncard := by
  obtain ⟨carrierInProof_26, _, _, _, f₁, ⟨f₂⟩⟩ := existsIsAlgClosed_3 (k := k) Ω₁ Ω₂
  obtain ⟨P₁, hP₁⟩ := comapEqO_2 f₁.toRingHom O₁
  obtain ⟨P₂, hP₂⟩ := comapEqO_2 f₂.toRingHom O₂
  have g₁ : S.GeneralPositionImpl (f₁ ∘ y₁) := (S.ringHomMemKerEq_6 f₁ y₁).trans h₁
  have g₂ : S.GeneralPositionImpl (f₂ ∘ y₂) := (S.ringHomMemKerEq_6 f₂ y₂).trans h₂
  obtain ⟨τ, hτ⟩ := ValuationHeightToolkit.D.subgroupEquiv_2 (g₁.trans g₂.symm)
  have e₁ := S.ncardIdentity_5 hS f₁ hP₁ l h₁
  have e₂ := S.ncardIdentity_5 hS f₂ hP₂ l h₂
  have hc : (P₁.comap τ.symm.toAlgHom.toRingHom).comap τ.toAlgHom.toRingHom = P₁ := by
    ext a; simp [ValuationSubring.mem_comap]
  have e₃ := S.ncardIdentity_5 hS τ.toAlgHom hc l g₁
  have d₁ := S.commutesAevalIdentity τ.toAlgHom hc (S.commutesAevalIdentity f₁ hP₁ c₁)
  have d₂ := S.commutesAevalIdentity f₂ hP₂ c₂
  have hτ' : (τ.toAlgHom : carrierInProof_26 → carrierInProof_26) ∘ (f₁ ∘ y₁) = f₂ ∘ y₂ := hτ
  rw [hτ'] at e₃ d₁
  rw [← e₁, ← e₂, ← e₃]
  exact le_antisymm (S.ncardBound_14 hS l g₂ d₂ d₁) (S.ncardBound_14 hS l g₂ d₁ d₂)
theorem algebraMapMemPolynomial (l : ℕ) {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) :
    ∃ e, 0 < e ∧ e ≤ S.d ^ (l * S.n) ∧ S.Loc l D e ∧ ∀ e', S.Loc l D e' → e' = e := by
  obtain ⟨Ω₀, _, _, _, y₀, valuationSubringRatFunc_4, hg₀, hc₀⟩ := S.existsIsAlgClosedValuationSubring h h'
  have hfin : (S.isOpenMemTarget valuationSubringRatFunc_4 l y₀).Finite :=
    (S.sMembership l (S.eNNRealIdentity^[l] y₀)).subset fun y' hy' => by exact ⟨hy'.1, hy'.2.1⟩
  have hmem : y₀ ∈ S.isOpenMemTarget valuationSubringRatFunc_4 l y₀ := ⟨hg₀.ge, rfl, fun i => by simp⟩
  refine ⟨(S.isOpenMemTarget valuationSubringRatFunc_4 l y₀).ncard, (Set.ncard_pos hfin).2 ⟨_, hmem⟩, ?_, ?_, ?_⟩
  · exact (Set.ncard_le_ncard (fun y' hy' => by exact ⟨hy'.1, hy'.2.1⟩) (S.sMembership l _)).trans
      (S.aevalEqEncard l _)
  · intro Ω _ _ _ y O hy hO
    exact S.ncardIdentity_4 hS l hy hg₀ hO hc₀
  · intro e' heImpl
    exact (heImpl Ω₀ y₀ valuationSubringRatFunc_4 hg₀ hc₀).symm
omit hS in
theorem polynomialMemB {T : Type} (B : Subring Ω) (s : Finset T) (f : T → Ω) (h : ∀ y ∈ s, f y ∈ B) (n : ℕ) :
    (∏ y ∈ s, (Polynomial.X - Polynomial.C (f y))).coeff n ∈ B := by
  have : ∏ y ∈ s, (Polynomial.X - Polynomial.C (f y)) ∈ Polynomial.lifts B.subtype := prod_mem fun y hy =>
    (Polynomial.mem_lifts _).2 ⟨Polynomial.X - Polynomial.C ⟨f y, h y hy⟩, by simp⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 this
  rw [← hq, Polynomial.coeff_map]; exact (q.coeff n).2

theorem monicEqAeval [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.GeneralPositionImpl z) (θ : S.R) : ∃ χ : Polynomial S.R, χ.Monic ∧
    χ.natDegree = S.d ^ (l * S.n) ∧ χ.map (aeval z : S.R →ₐ[k] Ω).toRingHom =
      ∏ y ∈ (S.sMembership l z).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ y ∈ (S.sMembership l z).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) := ⟨_, rfl⟩
  have hT : ∀ {y}, y ∈ (S.sMembership l z).toFinset ↔ S.subringInProof_3 y ∧ S.eNNRealIdentity^[l] y = z := (S.sMembership l z).mem_toFinset
  have hst : ∀ (τ : Ω ≃ₐ[S.detIdentity_2 z] Ω), ∀ y ∈ (S.sMembership l z).toFinset, τ ∘ y ∈ (S.sMembership l z).toFinset :=
    fun τ y hy => hT.2 ⟨(hT.1 hy).1.trans (aLeCard.comapIdentity_7 (τ.restrictScalars k).toAlgHom y).ge,
      (aLeCard.powIdentity_249 S (τ.restrictScalars k).toAlgHom y l).trans (by
        rw [(hT.1 hy).2]; exact funext fun i => τ.commutes (aLeCard.transitionMapImpl k z i))⟩
  have hfix : ∀ (τ : Ω ≃ₐ[S.detIdentity_2 z] Ω) n, τ (p.coeff n) = p.coeff n := fun τ n => by
    have : p.map (τ : Ω →+* Ω) = p := by
      rw [hp, Polynomial.map_prod]
      refine Finset.prod_bij (fun y _ => τ ∘ y) (hst τ) (fun a _ b _ h => τ.injective.comp_left h)
        (fun b hb => ⟨τ.symm ∘ b, hst τ.symm b hb, funext fun i => τ.apply_symm_apply _⟩) fun a _ => ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact congrArg (fun c => Polynomial.X - Polynomial.C c) (aLeCard.aevalIdentity_27 (τ.restrictScalars k).toAlgHom a θ).symm
    exact (Polynomial.coeff_map (τ : Ω →+* Ω) n).symm.trans (congrArg (·.coeff n) this)
  have hF : ∀ n, p.coeff n ∈ S.detIdentity_2 z := fun n => by
    have hs : p.coeff n ∈ separableClosure (S.detIdentity_2 z) Ω := by
      rw [hp]
      refine polynomialMemB (separableClosure (S.detIdentity_2 z) Ω).toSubring _ _ (fun y hy => ?_) n
      have : aeval y θ ∈ Algebra.adjoin k (Set.range y) := by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨θ, rfl⟩
      refine Algebra.adjoin_le (S := ((separableClosure (S.detIdentity_2 z) Ω).restrictScalars k).toSubalgebra) ?_ this
      rintro _ ⟨i, rfl⟩
      have := (S.isSeparableLePow hS (hT.1 hy).1 l i).1
      rwa [(hT.1 hy).2] at this
    have h1 := D.ncardEqFinrank (k := S.detIdentity_2 z) (fun _ : Unit => p.coeff n) fun _ => hs
    replace h1 := h1.symm.trans (Set.ncard_eq_one.2 ⟨fun _ => p.coeff n, Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, rfl⟩, by
      rintro _ ⟨τ, rfl⟩; exact funext fun _ => hfix τ n⟩⟩)
    have h2 : p.coeff n ∈ adjoin (S.detIdentity_2 z) (Set.range fun _ : Unit => p.coeff n) := subset_adjoin _ _ ⟨(), rfl⟩
    rw [finrank_eq_one_iff.1 h1] at h2
    obtain ⟨c, hc⟩ := mem_bot.1 h2
    exact hc ▸ c.2
  have hl : p ∈ Polynomial.lifts (aeval z : S.R →ₐ[k] Ω).toRingHom := (Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨P, hP⟩ := aLeCard.aevalEqA_3 (y := aLeCard.transitionMapImpl k z) (a := ⟨p.coeff n, hF n⟩)
      (by rw [aLeCard.evalIffIdealEq, hz]; exact S.normal) (aLeCard.adjoinEqTop_7 z) ((D.isIntegralIffMonic _ _).2 fun O' hO' => by
        obtain ⟨O, rfl, -⟩ := comapEqMvPolynomial O' (Empty.elim : Empty → Ω) algebraicIndependent_empty_type
        have o : Over k O := fun c => hO' _ (Subalgebra.algebraMap_mem _ c)
        change p.coeff n ∈ O.toSubring
        rw [hp]
        exact polynomialMemB _ _ _ (fun y hy => aLeCard.aevalMemAdjoin o (S.vMembership_30 l (hT.1 hy).1 O o (by
          rw [(hT.1 hy).2]; exact fun i => hO' _ (Algebra.subset_adjoin ⟨i, rfl⟩))) θ) n)
    exact ⟨P, (aLeCard.aevalIdentity_27 (adjoin k (Set.range z)).val (aLeCard.transitionMapImpl k z) P).trans (congrArg Subtype.val hP)⟩
  obtain ⟨χ, h1, h2, h3⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl
    (hp ▸ Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _)
  refine ⟨χ, h3, ?_, h1.trans hp⟩
  rw [h2, hp, Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _, ← S.subringEqPow_3 hS l hz,
    Set.ncard_eq_toFinset_card _ (S.sMembership l z)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

theorem aevalEqSMembership (l : ℕ) (θ : S.R) : ∃ χ : Polynomial S.R, χ.Monic ∧ χ.natDegree = S.d ^ (l * S.n) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (z : S.ι → Ω) (e : (S.ι → Ω) → ℕ), S.subringInProof_3 z →
      (∀ y, S.subringInProof_3 y → S.eNNRealIdentity^[l] y = z → S.Loc l (colLeSpan k y) (e y)) → χ.map (aeval z : S.R →ₐ[k] Ω).toRingHom =
        ∏ y ∈ (S.sMembership l z).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) ^ e y := by
  classical
  obtain ⟨L, _, _, _, z₀, hz₀⟩ := D.valuationIdentity_4 S.prime
  obtain ⟨χ, h1, h2, h3⟩ := S.monicEqAeval hS l hz₀ θ
  refine ⟨χ, h1, h2, fun Ω _ _ _ z e hz he => ?_⟩
  have hT : ∀ {y}, y ∈ (S.sMembership l z₀).toFinset ↔ S.subringInProof_3 y ∧ S.eNNRealIdentity^[l] y = z₀ := (S.sMembership l z₀).mem_toFinset
  have hT' : ∀ {y}, y ∈ (S.sMembership l z).toFinset ↔ S.subringInProof_3 y ∧ S.eNNRealIdentity^[l] y = z := (S.sMembership l z).mem_toFinset
  let f := (aeval z₀ : S.R →ₐ[k] L).toRingHom
  let ξ : f.range →+* Ω := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective
    ⟨(aeval z : S.R →ₐ[k] Ω).toRingHom, fun P hP => hz (hz₀.le (congrArg Subtype.val hP))⟩
  have hξ : ∀ P, ξ (f.rangeRestrict P) = aeval z P := fun P => RingHom.liftOfRightInverse_comp_apply _ _ _ _ P
  obtain ⟨O, hle, ρ, r1, r2⟩ := valuationIff_8 f.range ξ
  have o : Over k O := fun c => hle ⟨C c, aeval_C _ c⟩
  have hρ : ∀ c, ρ ⟨_, o c⟩ = algebraMap k Ω c := fun c => by
    have := (r1 (f.rangeRestrict (C c))).trans (hξ _)
    rw [aeval_C] at this
    rw [← this]; congr 1; exact Subtype.ext (aeval_C _ c).symm
  have hAevalXIdentity : ∀ i, z₀ i ∈ O := fun i => hle ⟨X i, aeval_X _ i⟩
  let r : L → Ω := fun a => if h : a ∈ O then ρ ⟨a, h⟩ else 0
  have hr : ∀ {a} (h : a ∈ O), r a = ρ ⟨a, h⟩ := fun h => dif_pos h
  have logHeightLeFinrank : ∀ {y : S.ι → L}, (∀ i, y i ∈ O) → ∀ P : S.R, aeval (r ∘ y) P = r (aeval y P) := fun {y} hy P => by
    rw [hr (aLeCard.aevalMemAdjoin o hy P), aevalIdentity_517 O o ρ hρ y hy P _ _ rfl]
    congr 2; exact funext fun i => hr (hy i)
  have hzzImpl : r ∘ z₀ = z := funext fun i => by
    have := (r1 (f.rangeRestrict (X i))).trans (hξ _)
    rw [aeval_X] at this
    rw [← this, Function.comp, hr (hAevalXIdentity i)]; congr 1; exact Subtype.ext (aeval_X _ i).symm
  have hO : ∀ {y}, y ∈ (S.sMembership l z₀).toFinset → ∀ i, y i ∈ O := fun hy =>
    S.vMembership_30 l (hT.1 hy).1 O o ((hT.1 hy).2.symm ▸ hAevalXIdentity)
  have hc : ∀ {y : S.ι → L}, (∀ i, y i ∈ O) → OverValuationCondition O y (colLeSpan k (r ∘ y)) := fun hy => ⟨o, hy, fun P => by
    change aeval _ P = 0 ↔ _
    rw [logHeightLeFinrank hy, hr (aLeCard.aevalMemAdjoin o hy P), r2]⟩
  obtain ⟨G, hG⟩ := aLeCard.submoduleIdentity_45 S l
  have hm : ∀ y ∈ (S.sMembership l z₀).toFinset, r ∘ y ∈ (S.sMembership l z).toFinset := fun y hy => hT'.2
    ⟨fun P hP => ((hc (hO hy)).2.2 P).2 (by rw [show aeval y P = 0 from (hT.1 hy).1 hP, map_zero]; exact zero_lt_one), by
      rw [← hG, ← hzzImpl, ← (hT.1 hy).2, ← hG]; exact funext fun i => logHeightLeFinrank (hO hy) _⟩
  have hred : ∀ (θ : S.R) (χ : Polynomial S.R), χ.map f =
      ∏ y ∈ (S.sMembership l z₀).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) →
      χ.map (aeval z : S.R →ₐ[k] Ω).toRingHom =
        ∏ y ∈ (S.sMembership l z₀).toFinset, (Polynomial.X - Polynomial.C (aeval (r ∘ y) θ)) := fun θ χ h => by
    let g : S.R →+* O := f.codRestrict O fun P => aLeCard.aevalMemAdjoin o hAevalXIdentity P
    have e1 : χ.map g = ∏ y ∈ (S.sMembership l z₀).toFinset.attach,
        (Polynomial.X - Polynomial.C (⟨aeval y.1 θ, aLeCard.aevalMemAdjoin o (hO y.2) θ⟩ : O)) := by
      apply Polynomial.map_injective O.subtype O.subtype_injective
      rw [Polynomial.map_map, Polynomial.map_prod]
      refine h.trans ((Finset.prod_attach _ _).symm.trans (Finset.prod_congr rfl fun y _ => ?_))
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
    have e2 : (aeval z : S.R →ₐ[k] Ω).toRingHom = ρ.comp g :=
      RingHom.ext fun P => ((r1 (f.rangeRestrict P)).trans (hξ P)).symm
    rw [e2, ← Polynomial.map_map, e1, Polynomial.map_prod, ← Finset.prod_attach (S.sMembership l z₀).toFinset]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, logHeightLeFinrank (hO y.2), hr]
  have hsur : ∀ w ∈ (S.sMembership l z).toFinset, ∃ y ∈ (S.sMembership l z₀).toFinset, r ∘ y = w := fun w hw => by
    obtain ⟨c, hc⟩ := D.cardNeOne (k := k) _ (S.sMembership l z)
    obtain ⟨ψ, -, -, hψ⟩ := S.monicEqAeval hS l hz₀ (∑ i, c i • X i)
    obtain ⟨y₁, a1, a2⟩ := S.subringEqY l (y := z₀) hz₀.ge
    have key : ∀ (K : Type) [Field K] [Algebra k K] (y : S.ι → K), aeval y (ψ.eval₂ (aeval G : S.R →ₐ[k] S.R).toRingHom
        (∑ i, c i • X i)) = (ψ.map (aeval (S.eNNRealIdentity^[l] y) : S.R →ₐ[k] K).toRingHom).eval (aeval y (∑ i, c i • X i : S.R)) := by
      intro K _ _ y
      refine (Polynomial.hom_eval₂ ψ _ (aeval y : S.R →ₐ[k] K).toRingHom _).trans ?_
      rw [Polynomial.eval_map, ← hG]
      congr 1
      exact RingHom.ext fun P => comp_aeval_apply G (aeval y) P
    have b1Impl : ψ.eval₂ (aeval G : S.R →ₐ[k] S.R).toRingHom (∑ i, c i • X i) ∈ S.I :=
      ((S.generalPositionIff_5 l a1).1 (a2.symm ▸ hz₀)).le ((key L y₁).trans (by
        rw [a2, hψ, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (hT.2 ⟨a1, a2⟩) (by
          rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self])))
    have b2Impl := (key Ω w).symm.trans ((hT'.1 hw).1 b1Impl)
    rw [(hT'.1 hw).2, hred _ ψ hψ, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at b2Impl
    obtain ⟨y, hy, b3Impl⟩ := b2Impl
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at b3Impl
    simp only [map_sum, map_smul, aeval_X] at b3Impl
    exact ⟨y, hy, hc (hT'.1 (hm y hy)) (hT'.1 hw) b3Impl.symm⟩
  rw [hred θ χ h3, ← Finset.prod_fiberwise_of_maps_to hm]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [Finset.prod_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2], Finset.prod_const]
  congr 1
  obtain ⟨y, hy, rfl⟩ := hsur w hw
  rw [← he _ (hT'.1 hw).1 (hT'.1 hw).2 L y O ((S.generalPositionIff_5 l (hT.1 hy).1).1 ((hT.1 hy).2.symm ▸ hz₀)) (hc (hO hy)),
    ← Set.ncard_coe_finset]
  congr 1
  ext y'
  rw [Finset.mem_coe, Finset.mem_filter, isOpenMemTarget, Set.mem_setOf_eq, (hT.1 hy).2, ← and_assoc, ← hT]
  refine and_congr_right fun hy' => funext_iff.trans (forall_congr' fun i => ?_)
  rw [Function.comp, Function.comp, hr (hO hy' i), hr (hO hy i), ← sub_eq_zero, ← map_sub, r2]; rfl

omit hS in
theorem polynomialEqSum_4 {T K : Type} [Field K] [DecidableEq K] (s : Finset T) (f : T → K) (e : T → ℕ)
    (b : K) : (∏ a ∈ s, (Polynomial.X - Polynomial.C (f a)) ^ e a).rootMultiplicity b =
      ∑ a ∈ s, if f a = b then e a else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.rootMultiplicity_mul, ih, Finset.sum_insert ha]
    · congr 1
      split_ifs with h
      · subst h; exact Polynomial.rootMultiplicity_X_sub_C_pow _ _
      · apply Polynomial.rootMultiplicity_eq_zero
        rw [Polynomial.IsRoot.def]
        simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact fun h' => h (sub_eq_zero.mp (pow_eq_zero_iff'.mp h').1).symm
    · exact mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
        (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))

omit hS in
theorem polynomialBound_60 {T K : Type} [Field K] [DecidableEq K] (s : Finset T) (f : T → K)
    (e : T → ℕ) (Λ : ℕ) (hf : Set.InjOn f s) (he : ∀ a ∈ s, e a ≤ Λ) (b : K) :
    (∏ a ∈ s, (Polynomial.X - Polynomial.C (f a)) ^ e a).rootMultiplicity b ≤ Λ := by
  rw [polynomialEqSum_4]
  by_cases hb : ∃ a ∈ s, f a = b
  · obtain ⟨a, ha, hab⟩ := hb
    rw [Finset.sum_eq_single a]
    · rw [if_pos hab]; exact he a ha
    · intro c hc hca
      rw [if_neg]
      intro hcb
      exact hca (hf hc ha (hcb.trans hab.symm))
    · intro h; exact absurd ha h
  · rw [Finset.sum_eq_zero]
    · exact Nat.zero_le _
    · intro a ha; rw [if_neg]; exact fun h => hb ⟨a, ha, h⟩

omit hS in
theorem ncardLePolynomial {T K : Type} [Field K] [DecidableEq K] (s : Finset T) (f : T → K)
    (e : T → ℕ) (he : ∀ a ∈ s, 0 < e a) (b : K) (t : Set T)
    (ht : ∀ a ∈ t, a ∈ s ∧ f a = b) :
    t.ncard ≤ (∏ a ∈ s, (Polynomial.X - Polynomial.C (f a)) ^ e a).rootMultiplicity b := by
  classical
  rw [polynomialEqSum_4, ← Finset.sum_filter]
  calc t.ncard ≤ (s.filter fun a => f a = b).card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun a ha => by simpa using ht a ha) (Finset.finite_toSet _)
    _ = ∑ a ∈ s.filter (fun a => f a = b), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun a ha => he a (Finset.mem_filter.mp ha).1

omit hS in
theorem isPrimeInProof_16 {T L : Type} [Field L] [Algebra k L] (y : T → L) : (colLeSpan k y).IsPrime :=
  RingHom.ker_isPrime _

omit hS in
theorem powEqPush_3 (l : ℕ) (y : S.ι → Ω) :
    colLeSpan k (S.eNNRealIdentity^[l] y) = S.push^[l] (colLeSpan k y) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply' S.eNNRealIdentity, Function.iterate_succ_apply' S.push, S.pushIdentity_2, ih]

omit hS in
theorem subringInProof_397 (l : ℕ) {y : S.ι → Ω} (h : S.subringInProof_3 y) : S.subringInProof_3 (S.eNNRealIdentity^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih => rw [Function.iterate_succ_apply' S.eNNRealIdentity]; exact ih.eNNRealIdentity

omit hS in
theorem pushIffBind (l : ℕ) (P : Ideal S.R) (ρ : S.R) :
    ρ ∈ S.push^[l] P ↔ (⇑(bind₁ S.F))^[l] ρ ∈ P := by
  induction l generalizing P with
  | zero => exact Iff.rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply S.push, ih, Function.iterate_succ_apply' (⇑(bind₁ S.F))]
    exact Iff.rfl

omit hS in
theorem aevalIdentity_574 (l : ℕ) (y : S.ι → Ω) (ρ : S.R) :
    aeval y ((⇑(bind₁ S.F))^[l] ρ) = aeval (S.eNNRealIdentity^[l] y) ρ := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply' (⇑(bind₁ S.F)), aeval_bind₁]
    exact ih (S.eNNRealIdentity y)

omit hS in
theorem powIdentity_670 {L : Type} [Field L] [Algebra k L] (φ : Ω →ₐ[k] L) (l : ℕ)
    (y : S.ι → Ω) : S.eNNRealIdentity^[l] (φ ∘ y) = φ ∘ S.eNNRealIdentity^[l] y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    have h1 : S.eNNRealIdentity (φ ∘ y) = φ ∘ S.eNNRealIdentity y := by
      funext i
      exact (MvPolynomial.comp_aeval_apply y φ (S.F i)).symm
    rw [Function.iterate_succ_apply, h1, ih]
    rfl

omit hS in
theorem aevalMvPolynomialEq {L : Type} [Field L] [Algebra k L] (φ : Ω →ₐ[k] L)
    (y : S.ι → Ω) :
    colLeSpan k (φ ∘ y) = colLeSpan k y := by
  ext P
  show aeval (fun i => φ (y i)) P = 0 ↔ aeval y P = 0
  rw [← MvPolynomial.comp_aeval_apply]
  exact map_eq_zero_iff φ (RingHom.injective φ.toRingHom)

omit hS in
theorem aevalMemO_19 {T L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (y : T → L) (hy : ∀ i, y i ∈ O) (Q : MvPolynomial T k) :
    aeval y Q ∈ O := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hO a
  | add p q hp hq => rw [map_add]; exact O.add_mem _ _ hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hp (hy i)

omit hS in
theorem aMemO_10 {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (s : Set L) (hs : s ⊆ O) : ∀ a ∈ Algebra.adjoin k s, a ∈ O := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact hs hx
  | algebraMap r => exact hO r
  | add _ _ _ _ hx hy => exact O.add_mem _ _ hx hy
  | mul _ _ _ _ hx hy => exact O.mul_mem _ _ hx hy

omit hS in
theorem aMembership_39 {L : Type} [Field L] [Algebra k L] (A : ValuationSubring L)
    (hA : Over k A) (j : ℕ) (w : S.ι → L) (hw : S.subringInProof_3 w) (h : ∀ i, S.eNNRealIdentity^[j] w i ∈ A)
    (i : S.ι) : w i ∈ A := by
  induction j generalizing w i with
  | zero => exact h i
  | succ j ih =>
    have h1 : ∀ i, S.eNNRealIdentity w i ∈ A := fun i => ih (S.eNNRealIdentity w) hw.eNNRealIdentity h i
    exact (ValuationHeightToolkit.D.isIntegralIffMonic _ (w i)).mp (S.isIntegralAdjoin_6 hw i) A
      (aMemO_10 A hA _ (by rintro _ ⟨i, rfl⟩; exact h1 i))

omit hS in
theorem valuationLtOne_177 {L : Type} [Field L] [Algebra k L] (A : ValuationSubring L) (hA : Over k A)
    (c : S.ι → k) (w u : S.ι → L) (h : ∀ i, A.valuation (w i - u i) < 1) :
    A.valuation (∑ i, c i • w i - ∑ i, c i • u i) < 1 := by
  rw [← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [← smul_sub, Algebra.smul_def, Valuation.map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (A.valuation_le_one ⟨_, hA (c i)⟩)) (h i)

omit hS in
theorem valuationLtOne_173 {K L : Type} [Field K] [Field L] [Algebra K L] (O : ValuationSubring K) :
    ∃ A : ValuationSubring L, (∀ x ∈ O, algebraMap K L x ∈ A) ∧
      ∀ x ∈ O, O.valuation x < 1 → A.valuation (algebraMap K L x) < 1 := by
  obtain ⟨A, hA, hloc⟩ :=
    IsLocalRing.exists_factor_valuationRing ((algebraMap K L).comp O.subtype)
  refine ⟨A, fun x hx => hA ⟨x, hx⟩, fun x hx hvImpl => ?_⟩
  have h1 : ¬ IsUnit (⟨x, hx⟩ : O) := by
    rw [O.valuation_eq_one_iff]; exact ne_of_lt hvImpl
  rcases A.valuation_lt_one_or_eq_one ⟨algebraMap K L x, hA ⟨x, hx⟩⟩ with h3 | h3
  · exact h3
  · exact absurd (hloc.map_nonunit _ ((A.valuation_eq_one_iff _).mpr h3)) h1

theorem ncardBound_10 {l Λ : ℕ} {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) (hΛ : ∀ D' e, D'.IsPrime → S.I ≤ D' →
    S.push^[l] D' = D → S.Loc l D' e → e ≤ Λ) : ∃ ρ ∉ D, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω)
      (O : ValuationSubring Ω) (P), S.subringInProof_3 y → OverValuationCondition O y P → ρ ∉ S.push^[l] P → (S.isOpenMemTarget O l y).ncard ≤ Λ := by
  classical
  obtain ⟨K, _, _, _, z, hz⟩ := ValuationHeightToolkit.D.valuationIdentity_4 h
  have hfin := S.sMembership l z
  obtain ⟨c, hc⟩ := ValuationHeightToolkit.D.cardNeOne (k := k) _ hfin
  obtain ⟨θ, algebraMapInProof_168⟩ : ∃ θ : S.R, ∀ (L : Type) [Field L] [Algebra k L] (w : S.ι → L),
      aeval w θ = ∑ i, c i • w i :=
    ⟨∑ i, MvPolynomial.C (c i) * X i, fun L _ _ w => by simp [Algebra.smul_def]⟩
  obtain ⟨χ, hOptionEquivLeftEqBy, -, hχ⟩ := S.aevalEqSMembership hS l θ
  have hE : ∀ (L : Type) [Field L] [Algebra k L] (w : S.ι → L), S.subringInProof_3 w →
      ∃ e, S.Loc l (colLeSpan k w) e ∧ 0 < e := by
    intro L _ _ w hw
    obtain ⟨e, he, -, hl, -⟩ := S.algebraMapMemPolynomial hS l (isPrimeInProof_16 w) hw
    exact ⟨e, hl, he⟩
  let E : (S.ι → K) → ℕ := fun w => if hw : S.subringInProof_3 w then Classical.choose (hE K w hw) else 0
  have hNormLeMul : ∀ w, S.subringInProof_3 w → S.eNNRealIdentity^[l] w = z → S.Loc l (colLeSpan k w) (E w) := by
    intro w hw _
    simp only [E, dif_pos hw]
    exact (Classical.choose_spec (hE K w hw)).1
  have hSubringEqUnfold : S.subringInProof_3 z := by show S.I ≤ colLeSpan k z; rw [hz]; exact h'
  have hMinimalPeriod_3 := hχ K z E hSubringEqUnfold hNormLeMul
  obtain ⟨ρ, hρ, hLamBound_4⟩ := ValuationHeightToolkit.D.coeffEqSum (aeval z : S.R →ₐ[k] K).toRingHom χ hOptionEquivLeftEqBy Λ (by
    intro a
    rw [hMinimalPeriod_3]
    refine polynomialBound_60 _ _ _ Λ ?_ ?_ a
    · intro w hw w' hw' heq
      have hw1 := (S.sMembership l z).mem_toFinset.mp hw
      have hw2Impl := (S.sMembership l z).mem_toFinset.mp hw'
      apply hc hw1 hw2Impl
      have e1 := algebraMapInProof_168 K w
      have e2 := algebraMapInProof_168 K w'
      simp only at heq ⊢
      rw [← e1, ← e2]
      exact heq
    · intro w hw
      have hw := (S.sMembership l z).mem_toFinset.mp hw
      exact hΛ _ _ (isPrimeInProof_16 w) hw.1 (by rw [← powEqPush_3, hw.2, hz])
        (hNormLeMul w hw.1 hw.2))
  refine ⟨ρ, fun hmem => hρ ?_, ?_⟩
  · rw [← hz] at hmem
    simpa [colLeSpan] using hmem
  intro Ω' _ _ y O P hy hP hPowEqLeMulOfOneLeRight_2
  obtain ⟨A, isCoprimeAlgebraMap_2, hAv⟩ := valuationLtOne_173 (L := AlgebraicClosure Ω') O
  let ι' : Ω' →ₐ[k] AlgebraicClosure Ω' :=
    IsScalarTower.toAlgHom k Ω' (AlgebraicClosure Ω')
  have hι' : ∀ x, ι' x = algebraMap Ω' (AlgebraicClosure Ω') x := fun x => rfl
  have epInProof_3 : Over k O := hP.1
  have hyO : ∀ i, y i ∈ O := hP.2.1
  have hCoefEqSumNonneg : Over k A := fun r => by
    have := isCoprimeAlgebraMap_2 _ (epInProof_3 r)
    rwa [← IsScalarTower.algebraMap_apply] at this
  have hyb : S.subringInProof_3 (ι' ∘ y) := by
    show S.I ≤ colLeSpan k (ι' ∘ y)
    rw [aevalMvPolynomialEq]
    exact hy
  have hMinimalPeriod_10 : ∀ i, (ι' ∘ y) i ∈ A := fun i => isCoprimeAlgebraMap_2 _ (hyO i)
  have hSubringIdentity_31 : S.subringInProof_3 (S.eNNRealIdentity^[l] (ι' ∘ y)) := subringInProof_397 S l hyb
  have hPowIdentity_974 : ∀ i, S.eNNRealIdentity^[l] (ι' ∘ y) i ∈ A := fun i => by
    have := aevalMemO_19 A hCoefEqSumNonneg _ hMinimalPeriod_10 ((⇑(bind₁ S.F))^[l] (X i))
    rwa [aevalIdentity_574, aeval_X] at this
  have hSubring : ∀ w, S.subringInProof_3 w → S.eNNRealIdentity^[l] w = S.eNNRealIdentity^[l] (ι' ∘ y) → ∀ i, w i ∈ A :=
    fun w hw hw2Impl i => aMembership_39 S A hCoefEqSumNonneg l w hw (by rw [hw2Impl]; exact hPowIdentity_974) i
  let E' : (S.ι → AlgebraicClosure Ω') → ℕ := fun w =>
    if hw : S.subringInProof_3 w then Classical.choose (hE _ w hw) else 0
  have hPowIdentity_882 : ∀ w, S.subringInProof_3 w → S.eNNRealIdentity^[l] w = S.eNNRealIdentity^[l] (ι' ∘ y) →
      S.Loc l (colLeSpan k w) (E' w) := by
    intro w hw _
    simp only [E', dif_pos hw]
    exact (Classical.choose_spec (hE _ w hw)).1
  have hByIdentity_434 : ∀ w, S.subringInProof_3 w → 0 < E' w := by
    intro w hw
    simp only [E', dif_pos hw]
    exact (Classical.choose_spec (hE _ w hw)).2
  have hAlgebraicClosureIdentity_8 := hχ (AlgebraicClosure Ω') (S.eNNRealIdentity^[l] (ι' ∘ y)) E' hSubringIdentity_31 hPowIdentity_882
  have hAevalEqBy : ∀ Q : S.R, aeval (S.eNNRealIdentity^[l] (ι' ∘ y)) Q ∈ A :=
    aevalMemO_19 A hCoefEqSumNonneg _ hPowIdentity_974
  obtain ⟨K2, _, _, red, -, -, hred, -⟩ := ValuationHeightToolkit.D.existsPresheafStalk A hCoefEqSumNonneg
  let ev : S.R →+* A :=
    { toFun := fun Q => ⟨aeval (S.eNNRealIdentity^[l] (ι' ∘ y)) Q, hAevalEqBy Q⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  let g : (S.ι → AlgebraicClosure Ω') → A := fun w =>
    if hw : aeval w θ ∈ A then ⟨aeval w θ, hw⟩ else 0
  have hg : ∀ w, (∀ i, w i ∈ A) → (g w : AlgebraicClosure Ω') = aeval w θ := by
    intro w hw
    simp only [g, dif_pos (aevalMemO_19 A hCoefEqSumNonneg w hw θ)]
  have logHeightLeFinrank : χ.map ev = ∏ w ∈ (S.sMembership l (S.eNNRealIdentity^[l] (ι' ∘ y))).toFinset,
      (Polynomial.X - Polynomial.C (g w)) ^ (E' w) := by
    apply Polynomial.map_injective A.subtype Subtype.val_injective
    rw [Polynomial.map_map, Polynomial.map_prod]
    have h1 : A.subtype.comp ev = (aeval (S.eNNRealIdentity^[l] (ι' ∘ y)) : S.R →ₐ[k] _).toRingHom :=
      RingHom.ext fun Q => rfl
    rw [h1, hAlgebraicClosureIdentity_8]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hw' := (S.sMembership l _).mem_toFinset.mp hw
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      ValuationSubring.coe_subtype, hg w (hSubring w hw'.1 hw'.2)]
  have hx : aeval (S.eNNRealIdentity^[l] (ι' ∘ y)) ρ = ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ)) := by
    rw [powIdentity_670, aevalIdentity_574]
    exact (MvPolynomial.comp_aeval_apply (S.eNNRealIdentity^[l] y) ι' ρ).symm
  have hRedDistinct : (red.comp ev) ρ ≠ 0 := by
    intro h0
    have hlt : A.valuation (aeval (S.eNNRealIdentity^[l] (ι' ∘ y)) ρ) < 1 := (hred (ev ρ)).mp h0
    rw [hx] at hlt
    have hnot : ¬ O.valuation (aeval y ((⇑(bind₁ S.F))^[l] ρ)) < 1 := by
      rw [← hP.2.2]
      exact fun hm => hPowEqLeMulOfOneLeRight_2 ((pushIffBind S l P ρ).mpr hm)
    have hxO := aevalMemO_19 O epInProof_3 y hyO ((⇑(bind₁ S.F))^[l] ρ)
    have hx1 : O.valuation (aeval y ((⇑(bind₁ S.F))^[l] ρ)) = 1 :=
      le_antisymm (O.valuation_le_one ⟨_, hxO⟩) (not_lt.mp hnot)
    have hx0 : aeval y ((⇑(bind₁ S.F))^[l] ρ) ≠ 0 := by
      intro h0Impl
      rw [h0Impl, Valuation.map_zero] at hx1
      exact zero_ne_one hx1
    have hxi : (aeval y ((⇑(bind₁ S.F))^[l] ρ))⁻¹ ∈ O :=
      O.mem_of_valuation_le_one _ (by rw [map_inv₀, hx1, inv_one])
    have h1 : A.valuation (ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ))⁻¹) ≤ 1 :=
      A.valuation_le_one ⟨_, isCoprimeAlgebraMap_2 _ hxi⟩
    have h2 : A.valuation (ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ)) *
        ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ))⁻¹) < 1 := by
      rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) hlt
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one, Valuation.map_one] at h2
    exact lt_irrefl _ h2
  have hbound := hLamBound_4 K2 (red.comp ev) hRedDistinct (red (g (ι' ∘ y)))
  rw [← Polynomial.map_map, logHeightLeFinrank, Polynomial.map_prod] at hbound
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hbound
  refine le_trans ?_ hbound
  have hinj : Function.Injective (fun w : S.ι → Ω' => ι' ∘ w) := fun a b hab =>
    funext fun i => (ι' : Ω' →+* AlgebraicClosure Ω').injective (congrFun hab i)
  rw [← Set.ncard_image_of_injective _ hinj]
  refine ncardLePolynomial _ (fun w => red (g w)) E' (fun w hw => hByIdentity_434 w
    ((S.sMembership l _).mem_toFinset.mp hw).1) _ _ ?_
  rintro _ ⟨y', ⟨hHyIdentity_2, minimalPeriodInProof_2, minimalPeriodInProof_3⟩, rfl⟩
  have hdiscInProof_2 : S.subringInProof_3 (ι' ∘ y') := by
    show S.I ≤ colLeSpan k (ι' ∘ y')
    rw [aevalMvPolynomialEq]
    exact hHyIdentity_2
  have happ : S.eNNRealIdentity^[l] (ι' ∘ y') = S.eNNRealIdentity^[l] (ι' ∘ y) := by
    rw [powIdentity_670, powIdentity_670, minimalPeriodInProof_2]
  refine ⟨(S.sMembership l _).mem_toFinset.mpr ⟨hdiscInProof_2, happ⟩, ?_⟩
  show red (g (ι' ∘ y')) = red (g (ι' ∘ y))
  rw [← sub_eq_zero, ← map_sub, hred]
  have hc1 : ((g (ι' ∘ y') - g (ι' ∘ y) : A) : AlgebraicClosure Ω') =
      aeval (ι' ∘ y') θ - aeval (ι' ∘ y) θ := by
    rw [← hg _ (hSubring _ hdiscInProof_2 happ), ← hg _ hMinimalPeriod_10]
    rfl
  rw [hc1, algebraMapInProof_168, algebraMapInProof_168]
  refine valuationLtOne_177 S A hCoefEqSumNonneg c _ _ fun i => ?_
  have hviImpl := minimalPeriodInProof_3 i
  have hmi : y' i - y i ∈ O := O.mem_of_valuation_le_one _ (le_of_lt hviImpl)
  have := hAv _ hmi hviImpl
  rwa [map_sub] at this
omit hS [IsAlgClosed k] in
theorem resultantIffSeparable {K : Type} [Field K] {f : Polynomial K} (hf : f.Monic) {N : ℕ}
    (hN : f.natDegree = N) :
    f.resultant (Polynomial.derivative f) N (N - 1) ≠ 0 ↔ f.Separable := by
  have hg : (Polynomial.derivative f).natDegree ≤ N - 1 :=
    hN ▸ Polynomial.natDegree_derivative_le f
  obtain ⟨j, hj⟩ : ∃ j, N - 1 = (Polynomial.derivative f).natDegree + j :=
    ⟨_, (Nat.add_sub_cancel' hg).symm⟩
  rw [hj, Polynomial.resultant_add_right_deg _ _ _ _ j le_rfl]
  have h1 : f.coeff N = 1 := hN ▸ hf.coeff_natDegree
  rw [h1, one_pow, one_mul, ← hN, ← isUnit_iff_ne_zero,
    Polynomial.isUnit_resultant_iff_isCoprime hf]
  rfl

omit hS [IsAlgClosed k] in
theorem aevalMemO_23 {ι : Type} (O : ValuationSubring Ω) (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

theorem existsIsAlgClosedSubring : ∃ Δ ∉ S.I, (∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (z : S.ι → Ω), S.subringInProof_3 z →
    aeval z Δ ≠ 0 → {y | S.subringInProof_3 y ∧ S.eNNRealIdentity y = z}.ncard = S.d ^ S.n) ∧
    (∀ D : Ideal S.R, D.IsPrime → S.I ≤ D → S.LocGeneralPositionCondition D → Δ ∈ S.push D) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (O : ValuationSubring Ω) (D) (E : IntermediateField k Ω)
      (v : PlaceImpl k E), O.comap (algebraMap E Ω) = valuationSubringInProof_12 v → S.GeneralPositionImpl y → OverValuationCondition O y D → Δ ∉ S.push D → S.detIdentity_2 (S.eNNRealIdentity y) ≤ E → ValuationCondition_18 O (E ⊔ S.detIdentity_2 y : IntermediateField k Ω) E := by
  classical
  obtain ⟨K0, _, _, _, y0Impl, hy0⟩ := ValuationHeightToolkit.D.valuationIdentity_4 (k := k) S.prime
  have hSubringIdentity_63 : S.subringInProof_3 y0Impl := hy0.ge
  have hG0Impl : S.GeneralPositionImpl (S.eNNRealIdentity y0Impl) := (S.generalPositionIff hSubringIdentity_63).2 hy0
  have hToAffineEqSubset := S.sMembership 1 (S.eNNRealIdentity y0Impl)
  obtain ⟨c, hc⟩ := ValuationHeightToolkit.D.cardNeOne (k := k) _ hToAffineEqSubset
  set θ : S.R := ∑ i, C (c i) * X i with eNNRealOfReal_14
  have hθ : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω'),
      aeval y θ = ∑ i, c i • y i := by
    intro Ω' _ _ y
    simp [eNNRealOfReal_14, Algebra.smul_def]
  obtain ⟨χ, hmonImpl, hdegImpl, hprodImpl⟩ := S.aevalEqSMembership hS 1 θ
  have coeffInProof_54 : χ.natDegree = S.d ^ S.n := by simpa using hdegImpl
  have inlInr : 0 < S.d ^ S.n := pow_pos (by have := S.two_le; omega) _
  have hloc : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (_ : S.subringInProof_3 y),
      ∃ e, 0 < e ∧ S.Loc 1 (colLeSpan k y) e := by
    intro Ω' _ _ y h
    have hp : (colLeSpan k y).IsPrime := RingHom.ker_isPrime _
    obtain ⟨e, he, -, hl, -⟩ := S.algebraMapMemPolynomial hS 1 hp h
    exact ⟨e, he, hl⟩
  have hP : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] [IsAlgClosed Ω'] (z : S.ι → Ω'), S.subringInProof_3 z →
      ∃ e : (S.ι → Ω') → ℕ, (∀ y, S.subringInProof_3 y → 0 < e y ∧ S.Loc 1 (colLeSpan k y) (e y)) ∧
        χ.map (aeval z).toRingHom = ∏ y ∈ (S.sMembership 1 z).toFinset,
          (Polynomial.X - Polynomial.C (aeval y θ)) ^ e y := by
    intro Ω' _ _ _ z hz
    refine ⟨fun y => if h : S.subringInProof_3 y then (hloc Ω' y h).choose else 0, fun y hy => ?_, ?_⟩
    · simp only [hy, ↓reduceDIte]; exact (hloc Ω' y hy).choose_spec
    · refine hprodImpl Ω' z _ hz fun y hy _ => ?_
      simp only [hy, ↓reduceDIte]; exact (hloc Ω' y hy).choose_spec.2
  have hsep : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (z : S.ι → Ω'),
      aeval z (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1)) ≠ 0 ↔
        (χ.map (aeval z).toRingHom).Separable := by
    intro Ω' _ _ z
    rw [← resultantIffSeparable (hmonImpl.map _) ((hmonImpl.natDegree_map _).trans coeffInProof_54),
      Polynomial.derivative_map, Polynomial.resultant_map_map]
    rfl
  have hinj : ∀ a ∈ (S.sMembership 1 (S.eNNRealIdentity y0Impl)).toFinset,
      ∀ b ∈ (S.sMembership 1 (S.eNNRealIdentity y0Impl)).toFinset, aeval a θ = aeval b θ → a = b := by
    intro a ha b hb hab
    refine hc ((Set.Finite.mem_toFinset _).1 ha) ((Set.Finite.mem_toFinset _).1 hb) ?_
    simpa [hθ] using hab
  have hcard0 : (S.sMembership 1 (S.eNNRealIdentity y0Impl)).toFinset.card = S.d ^ S.n := by
    have := S.subringEqPow_3 hS 1 hG0Impl
    rw [Set.ncard_eq_toFinset_card _ (S.sMembership 1 (S.eNNRealIdentity y0Impl))] at this
    simpa using this
  refine ⟨χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1), ?_, ?_, ?_, ?_⟩
  · intro hmem
    have hSubringIdentity_49 : S.subringInProof_3 (S.eNNRealIdentity y0Impl) := hG0Impl.ge
    obtain ⟨e, he, hmapImpl⟩ := hP K0 (S.eNNRealIdentity y0Impl) hSubringIdentity_49
    have hmemS : ∀ y ∈ (S.sMembership 1 (S.eNNRealIdentity y0Impl)).toFinset, S.subringInProof_3 y :=
      fun y hy => ((Set.Finite.mem_toFinset _).1 hy).1
    have hsum : ∑ y ∈ (S.sMembership 1 (S.eNNRealIdentity y0Impl)).toFinset, e y = S.d ^ S.n := by
      have := congrArg Polynomial.natDegree hmapImpl
      rw [hmonImpl.natDegree_map, coeffInProof_54, Polynomial.natDegree_prod_of_monic _ _
        (fun y _ => (Polynomial.monic_X_sub_C _).pow _)] at this
      rw [Finset.sum_congr rfl fun y _ => by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]] at this
      exact this.symm
    have h1 : ∀ y ∈ (S.sMembership 1 (S.eNNRealIdentity y0Impl)).toFinset, e y = 1 := by
      have := (Finset.sum_eq_sum_iff_of_le (f := fun _ => 1) (g := e)
        (s := (S.sMembership 1 (S.eNNRealIdentity y0Impl)).toFinset)
        fun y hy => (he y (hmemS y hy)).1).1
          (by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard0, hsum])
      exact fun y hy => (this y hy).symm
    have hspImpl : (χ.map (aeval (S.eNNRealIdentity y0Impl)).toRingHom).Separable := by
      rw [hmapImpl, Finset.prod_congr rfl fun y hy => by rw [h1 y hy, pow_one]]
      exact Polynomial.separable_prod_X_sub_C_iff'.2 hinj
    refine (hsep K0 (S.eNNRealIdentity y0Impl)).2 hspImpl ?_
    exact (RingHom.mem_ker).1 (hSubringIdentity_49 hmem)
  · intro Ω' _ _ _ z hz hΔ
    obtain ⟨e, he, hmapImpl⟩ := hP Ω' z hz
    have hspImpl := (hsep Ω' z).1 hΔ
    have hle := S.aevalEqEncard 1 z
    rw [Set.ncard_eq_toFinset_card _ (S.sMembership 1 z), one_mul] at hle
    show {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[1] y = z}.ncard = S.d ^ S.n
    rw [Set.ncard_eq_toFinset_card _ (S.sMembership 1 z)]
    refine le_antisymm hle ?_
    have rEqZero : χ.map (aeval z).toRingHom ≠ 0 := (hmonImpl.map _).ne_zero
    have hroots : (χ.map (aeval z).toRingHom).roots.toFinset ⊆
        (S.sMembership 1 z).toFinset.image fun y => aeval y θ := by
      intro a ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots rEqZero, Polynomial.IsRoot, hmapImpl,
        Polynomial.eval_prod, Finset.prod_eq_zero_iff] at ha
      obtain ⟨y, hy, hy0⟩ := ha
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hy0
      exact Finset.mem_image.2 ⟨y, hy, (sub_eq_zero.1 (pow_eq_zero_iff'.1 hy0).1).symm⟩
    calc S.d ^ S.n = (χ.map (aeval z).toRingHom).roots.card := by
          rw [IsAlgClosed.card_roots_eq_natDegree, hmonImpl.natDegree_map, coeffInProof_54]
      _ = (χ.map (aeval z).toRingHom).roots.toFinset.card :=
          (Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hspImpl)).symm
      _ ≤ _ := Finset.card_le_card hroots
      _ ≤ _ := Finset.card_image_le
  · intro D hD hID hcrit
    by_contra hnot
    simp only [TwoLeIdealMvPolynomialTrdegData.LocGeneralPositionCondition] at hcrit
    apply hcrit
    obtain ⟨K1, _, _, _, w, hw⟩ := ValuationHeightToolkit.D.valuationIdentity_4 (k := k) hD
    have hSubringIdentity_58 : S.subringInProof_3 w := by show S.I ≤ colLeSpan k w; rw [hw]; exact hID
    have hSubringIdentity_49 : S.subringInProof_3 (S.eNNRealIdentity w) := hSubringIdentity_58.eNNRealIdentity
    obtain ⟨e, he, hmapImpl⟩ := hP K1 (S.eNNRealIdentity w) hSubringIdentity_49
    have integerInProof_26 : aeval (S.eNNRealIdentity w) (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n)
        (S.d ^ S.n - 1)) ≠ 0 := by
      intro h0
      apply hnot
      show _ ∈ Ideal.comap _ D
      rw [Ideal.mem_comap, ← hw]
      show _ ∈ RingHom.ker _
      rw [RingHom.mem_ker, MvPolynomial.aeval_bind₁]
      exact h0
    have hspImpl := (hsep K1 (S.eNNRealIdentity w)).1 integerInProof_26
    have hSMembershipIdentity_2 : w ∈ (S.sMembership 1 (S.eNNRealIdentity w)).toFinset :=
      (Set.Finite.mem_toFinset _).2 ⟨hSubringIdentity_58, rfl⟩
    have hdvd : (Polynomial.X - Polynomial.C (aeval w θ)) ^ e w ∣
        χ.map (aeval (S.eNNRealIdentity w)).toRingHom := by
      rw [hmapImpl]; exact Finset.dvd_prod_of_mem _ hSMembershipIdentity_2
    have hle : e w ≤ 1 := ((Polynomial.le_rootMultiplicity_iff (hmonImpl.map _).ne_zero).2 hdvd).trans
      (Polynomial.rootMultiplicity_le_one_of_separable hspImpl _)
    have h1 : e w = 1 := le_antisymm hle (he w hSubringIdentity_58).1
    have := (he w hSubringIdentity_58).2
    rwa [h1, hw] at this
  · intro Ω' _ _ y O D E v hvImpl hy hctr hΔ hE
    let G : S.ι ⊕ Unit → S.R := Sum.elim S.F fun _ => θ
    have hAevalIdentity_47 : ∀ P : S.R, aeval y0Impl P ∈ S.detIdentity_2 y0Impl := fun P =>
      IntermediateField.algebra_adjoin_le_adjoin k _
        (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
    have hLogBound_48 : S.detIdentity_2 (S.eNNRealIdentity y0Impl) ≤ S.detIdentity_2 y0Impl := by
      rw [TwoLeIdealMvPolynomialTrdegData.detIdentity_2, IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩; exact hAevalIdentity_47 (S.F j)
    have hrank : Module.finrank (S.detIdentity_2 (S.eNNRealIdentity y0Impl)) (IntermediateField.extendScalars hLogBound_48) =
        S.d ^ S.n := by
      rw [← IntermediateField.relfinrank_eq_finrank_of_le hLogBound_48]; exact S.detIdentityEqPow hy0
    have : FiniteDimensional (S.detIdentity_2 (S.eNNRealIdentity y0Impl)) (IntermediateField.extendScalars hLogBound_48) :=
      Module.finite_of_finrank_pos (hrank ▸ inlInr)
    have hAevalIdentity_170 : aeval y0Impl θ ∈ IntermediateField.extendScalars hLogBound_48 :=
      (IntermediateField.mem_extendScalars hLogBound_48).2 (hAevalIdentity_47 θ)
    have hint : IsIntegral (S.detIdentity_2 (S.eNNRealIdentity y0Impl)) (aeval y0Impl θ) :=
      IntermediateField.isIntegral_iff.1
        (IsIntegral.of_finite (S.detIdentity_2 (S.eNNRealIdentity y0Impl)) (⟨_, hAevalIdentity_170⟩ : IntermediateField.extendScalars hLogBound_48))
    have hroots : (S.sMembership 1 (S.eNNRealIdentity y0Impl)).toFinset.image (fun y => aeval y θ) ⊆
        ((minpoly (S.detIdentity_2 (S.eNNRealIdentity y0Impl)) (aeval y0Impl θ)).map
          (algebraMap (S.detIdentity_2 (S.eNNRealIdentity y0Impl)) K0)).roots.toFinset := by
      intro a ha
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨hBoxConditionGtAlgebraMap, hAevalEqBy_5⟩ := (Set.Finite.mem_toFinset _).1 hy'
      have happ : S.eNNRealIdentity y' = S.eNNRealIdentity y0Impl := hAevalEqBy_5
      have hG' : S.GeneralPositionImpl y' := (S.generalPositionIff hBoxConditionGtAlgebraMap).1 (happ ▸ hG0Impl)
      obtain ⟨τ, hτ⟩ := ValuationHeightToolkit.D.subgroupEquiv_2 (hy0.trans hG'.symm)
      have hPBound_7 : ∀ P : S.R, τ (aeval y0Impl P) = aeval y' P := by
        intro P
        rw [← hτ]
        induction P using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp => simp [hp]
      have hfix : ∀ x ∈ S.detIdentity_2 (S.eNNRealIdentity y0Impl), τ x = x := by
        intro x hx
        simp only [TwoLeIdealMvPolynomialTrdegData.detIdentity_2] at hx
        induction hx using IntermediateField.adjoin_induction with
        | mem x hx =>
          obtain ⟨j, rfl⟩ := hx
          show τ (aeval y0Impl (S.F j)) = aeval y0Impl (S.F j)
          rw [hPBound_7]; exact congrFun happ j
        | algebraMap x => exact τ.commutes x
        | add x y _ _ hx hy => rw [map_add, hx, hy]
        | inv x _ hx => rw [map_inv₀, hx]
        | mul x y _ _ hx hy => rw [map_mul, hx, hy]
      let mvPolynomialInProof_1027 : K0 →ₐ[S.detIdentity_2 (S.eNNRealIdentity y0Impl)] K0 :=
        { τ.toAlgHom.toRingHom with commutes' := fun x => hfix x x.2 }
      have hAevalIdentity_197 : mvPolynomialInProof_1027 (aeval y0Impl θ) = aeval y' θ := hPBound_7 θ
      rw [Multiset.mem_toFinset,
        Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hint)),
        Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, ← hAevalIdentity_197,
        Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hA : IntermediateField.adjoin (S.detIdentity_2 (S.eNNRealIdentity y0Impl)) {aeval y0Impl θ} =
        IntermediateField.extendScalars hLogBound_48 := by
      refine IntermediateField.eq_of_le_of_finrank_le
        ((IntermediateField.adjoin_simple_le_iff).2 hAevalIdentity_170) ?_
      rw [hrank, IntermediateField.adjoin.finrank hint]
      calc S.d ^ S.n
          = ((S.sMembership 1 (S.eNNRealIdentity y0Impl)).toFinset.image (fun y => aeval y θ)).card := by
            rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h), hcard0]
        _ ≤ _ := Finset.card_le_card hroots
        _ ≤ _ := Multiset.toFinset_card_le _
        _ ≤ _ := Polynomial.card_roots' _
        _ = _ := Polynomial.natDegree_map _
    have hIntermediateFieldEqBy_5 : ∀ i, y0Impl i ∈ IntermediateField.adjoin k (Set.range fun j => aeval y0Impl (G j)) := by
      intro i
      have h1 : y0Impl i ∈
          (IntermediateField.adjoin (S.detIdentity_2 (S.eNNRealIdentity y0Impl)) {aeval y0Impl θ}).restrictScalars k := by
        show y0Impl i ∈ IntermediateField.adjoin (S.detIdentity_2 (S.eNNRealIdentity y0Impl)) {aeval y0Impl θ}
        rw [hA, IntermediateField.mem_extendScalars]
        exact IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
      rw [IntermediateField.restrictScalars_adjoin] at h1
      refine (IntermediateField.adjoin_le_iff.2 ?_) h1
      rintro x (hx | hx)
      · have hL : S.detIdentity_2 (S.eNNRealIdentity y0Impl) ≤
            IntermediateField.adjoin k (Set.range fun j => aeval y0Impl (G j)) := by
          rw [TwoLeIdealMvPolynomialTrdegData.detIdentity_2, IntermediateField.adjoin_le_iff]
          rintro _ ⟨j, rfl⟩
          exact IntermediateField.subset_adjoin k _ ⟨Sum.inl j, rfl⟩
        exact hL hx
      · rw [Set.mem_singleton_iff] at hx; subst hx
        exact IntermediateField.subset_adjoin k _ ⟨Sum.inr (), rfl⟩
    have hmemI : ∀ P : S.R, P ∈ S.I ↔ aeval y0Impl P = 0 := fun P => by
      rw [← hy0]; exact RingHom.mem_ker
    have hAevalIff_3 : ∀ P : S.R, P ∈ S.I ↔ aeval y P = 0 := fun P => by
      rw [← hy]; exact RingHom.mem_ker
    have hprim : ∀ i, ∃ P Q : MvPolynomial (S.ι ⊕ Unit) k, bind₁ G Q ∉ S.I ∧
        bind₁ G Q * X i - bind₁ G P ∈ S.I := by
      intro i
      obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.1 (hIntermediateFieldEqBy_5 i)
      rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
      obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hr
      obtain ⟨Q, rfl⟩ := (AlgHom.mem_range _).1 hs
      by_cases hQ : aeval (fun j => aeval y0Impl (G j)) Q = 0
      · refine ⟨0, 1, ?_, ?_⟩
        · rw [hmemI]; simp
        · rw [hmemI]; simp [hrs, hQ]
      · refine ⟨P, Q, ?_, ?_⟩
        · rw [hmemI, MvPolynomial.aeval_bind₁]; exact hQ
        · rw [hmemI, map_sub, map_mul, MvPolynomial.aeval_bind₁, MvPolynomial.aeval_bind₁,
            aeval_X, hrs]
          field_simp
          ring
    obtain ⟨hO, hyO, dvdTrans_3⟩ := hctr
    have hCircleMapDistinct : ∀ P : S.R, aeval y P ∈ O := aevalMemO_23 O hO hyO
    have logHeightLeFinrank : ∀ (Ω'' : Type) [Field Ω''] [Algebra k Ω''] (y : S.ι → Ω'') (p : Polynomial S.R),
        p.eval₂ (aeval (S.eNNRealIdentity y)).toRingHom (aeval y θ) =
          aeval y (p.eval₂ (bind₁ S.F).toRingHom θ) := by
      intro Ω'' _ _ y p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [Polynomial.eval₂_add, hp, hq, map_add]
      | monomial n a =>
        simp only [Polynomial.eval₂_monomial, map_mul, map_pow, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_bind₁]
        rfl
    have hAlgebraMapMvPolynomial : χ.eval₂ (bind₁ S.F).toRingHom θ ∈ S.I := by
      rw [hmemI, ← logHeightLeFinrank K0 y0Impl χ]
      obtain ⟨e, he, hmapImpl⟩ := hP K0 (S.eNNRealIdentity y0Impl) hG0Impl.ge
      rw [← Polynomial.eval_map, hmapImpl, Polynomial.eval_prod]
      exact Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 ⟨hSubringIdentity_63, rfl⟩)
        (by rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_pow (he y0Impl hSubringIdentity_63).1.ne'])
    have oneLeExpExp : χ.eval₂ (aeval (S.eNNRealIdentity y)).toRingHom (aeval y θ) = 0 := by
      rw [logHeightLeFinrank]; exact (hAevalIff_3 _).1 hAlgebraMapMvPolynomial
    obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
      (m := S.d ^ S.n) (n := S.d ^ S.n - 1) χ (Polynomial.derivative χ) coeffInProof_54.le
      ((Polynomial.natDegree_derivative_le χ).trans (by rw [coeffInProof_54])) (Or.inl inlInr.ne')
    have h2 := congrArg (Polynomial.eval₂ (aeval (S.eNNRealIdentity y)).toRingHom (aeval y θ)) hpq
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      oneLeExpExp, zero_mul, zero_add] at h2
    have hValuationEqWithZero : O.valuation ((aeval (S.eNNRealIdentity y)).toRingHom
        (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1))) = 1 := by
      have h3 : (aeval (S.eNNRealIdentity y)).toRingHom
          (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1)) =
          aeval y (bind₁ S.F
            (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1))) := by
        rw [MvPolynomial.aeval_bind₁]; rfl
      rw [h3]
      refine le_antisymm ((O.valuation_le_one_iff _).2 (hCircleMapDistinct _)) ?_
      rw [← not_lt, ← dvdTrans_3]
      exact hΔ
    have hValuationPolynomial : O.valuation ((Polynomial.derivative χ).eval₂ (aeval (S.eNNRealIdentity y)).toRingHom
        (aeval y θ)) = 1 := by
      have ha : (Polynomial.derivative χ).eval₂ (aeval (S.eNNRealIdentity y)).toRingHom (aeval y θ) ∈ O := by
        rw [logHeightLeFinrank]; exact hCircleMapDistinct _
      have hb : q.eval₂ (aeval (S.eNNRealIdentity y)).toRingHom (aeval y θ) ∈ O := by
        rw [logHeightLeFinrank]; exact hCircleMapDistinct _
      have hab := congrArg O.valuation h2
      rw [map_mul, hValuationEqWithZero] at hab
      refine le_antisymm ((O.valuation_le_one_iff _).2 ha) ?_
      calc (1 : _) = _ := hab.symm
        _ ≤ _ := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hb)
    have hV := valuationConditionIntermediate O E v hvImpl (χ.map (aeval (S.eNNRealIdentity y)).toRingHom) (hmonImpl.map _)
      (fun i => ⟨?_, ?_⟩) (θ := aeval y θ) (by rw [Polynomial.eval_map]; exact oneLeExpExp)
      (by rw [Polynomial.derivative_map, Polynomial.eval_map]; exact hValuationPolynomial)
    rotate_left
    · rw [Polynomial.coeff_map]
      exact hE (IntermediateField.algebra_adjoin_le_adjoin k _
        (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩))
    · rw [Polynomial.coeff_map]
      have h3 : (aeval (S.eNNRealIdentity y)).toRingHom (χ.coeff i) = aeval y (bind₁ S.F (χ.coeff i)) := by
        rw [MvPolynomial.aeval_bind₁]; rfl
      rw [h3]; exact hCircleMapDistinct _
    have hfy : S.detIdentity_2 y ≤ E ⊔ IntermediateField.adjoin k {aeval y θ} := by
      rw [TwoLeIdealMvPolynomialTrdegData.detIdentity_2, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      obtain ⟨P, Q, hQ, hPQ⟩ := hprim i
      have complexInProof_11 : aeval y (bind₁ G Q) ≠ 0 := fun h0 => hQ ((hAevalIff_3 _).2 h0)
      have hMinimalPeriod_12 := (hAevalIff_3 _).1 hPQ
      rw [map_sub, map_mul, aeval_X, sub_eq_zero] at hMinimalPeriod_12
      have hAevalEqBy : ∀ R : MvPolynomial (S.ι ⊕ Unit) k,
          aeval y (bind₁ G R) ∈ E ⊔ IntermediateField.adjoin k {aeval y θ} := by
        intro R
        rw [MvPolynomial.aeval_bind₁]
        have hsub : Algebra.adjoin k (Set.range fun j => aeval y (G j)) ≤
            (E ⊔ IntermediateField.adjoin k {aeval y θ}).toSubalgebra := by
          refine Algebra.adjoin_le ?_
          rintro _ ⟨j, rfl⟩
          rcases j with j | u
          · exact (le_sup_left : E ≤ _) (hE (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩))
          · exact (le_sup_right : IntermediateField.adjoin k {aeval y θ} ≤ _)
              (IntermediateField.mem_adjoin_simple_self k _)
        exact hsub (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨R, rfl⟩)
      have : y i = aeval y (bind₁ G P) / aeval y (bind₁ G Q) := by
        rw [eq_div_iff complexInProof_11, mul_comm]; exact hMinimalPeriod_12
      rw [this]
      exact div_mem (hAevalEqBy P) (hAevalEqBy Q)
    intro a ha
    exact hV a (sup_le le_sup_left hfy ha)

theorem aevalDistinct_35 (l : ℕ) (θ : S.R) : ∃ g' : S.R, ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (z : S.ι → Ω), S.subringInProof_3 z →
      (aeval z g' ≠ 0 ↔ ∀ y, S.subringInProof_3 y → S.eNNRealIdentity^[l] y = z → aeval y θ ≠ 0) := by
  classical
  obtain ⟨χ, -, -, hχ⟩ := S.aevalEqSMembership hS l θ
  refine ⟨χ.coeff 0, fun Ω _ _ _ z hz => ?_⟩
  have hex : ∀ y : S.ι → Ω, S.subringInProof_3 y → ∃ e, 0 < e ∧ e ≤ S.d ^ (l * S.n) ∧ S.Loc l (colLeSpan k y) e ∧
      ∀ e', S.Loc l (colLeSpan k y) e' → e' = e := fun y hy =>
    S.algebraMapMemPolynomial hS l (RingHom.ker_isPrime (aeval y : S.R →ₐ[k] Ω)) hy
  let e : (S.ι → Ω) → ℕ := fun y => if h : S.subringInProof_3 y then Classical.choose (hex y h) else 0
  have he : ∀ y, S.subringInProof_3 y → 0 < e y ∧ S.Loc l (colLeSpan k y) (e y) := by
    intro y hy
    simp only [e, dif_pos hy]
    exact ⟨(Classical.choose_spec (hex y hy)).1, (Classical.choose_spec (hex y hy)).2.2.1⟩
  have h1 := hχ Ω z e hz fun y hy _ => (he y hy).2
  have h2 : aeval z (χ.coeff 0) = ∏ y ∈ (S.sMembership l z).toFinset, (0 - aeval y θ) ^ e y := by
    have h3 := congrArg (fun p => Polynomial.coeff p 0) h1
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h3
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h3
    exact h3
  rw [h2, Finset.prod_ne_zero_iff]
  constructor
  · intro h y hy hyz h0
    have hm : y ∈ (S.sMembership l z).toFinset := by simp [hy, hyz]
    exact h y hm (by rw [h0, sub_zero, zero_pow (he y hy).1.ne'])
  · intro h y hm
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hm
    exact pow_ne_zero _ (by rw [zero_sub, neg_ne_zero]; exact h y hm.1 hm.2)

theorem generalPositionIff_4 {y : S.ι → Ω} (h : S.subringInProof_3 y) (l : ℕ) :
    S.GeneralPositionImpl (S.eNNRealIdentity^[l] y) ↔ S.GeneralPositionImpl y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, ih h.eNNRealIdentity, S.generalPositionIff h]

theorem subringBound_28 [IsAlgClosed Ω] {Δ : S.R} (hfull : ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (z : S.ι → Ω), S.subringInProof_3 z → aeval z Δ ≠ 0 →
      {y | S.subringInProof_3 y ∧ S.eNNRealIdentity y = z}.ncard = S.d ^ S.n)
    (z : S.ι → Ω) (j : ℕ) :
    S.d ^ S.n * {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j] y = z ∧ aeval y Δ ≠ 0}.ncard ≤
      {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j + 1] y = z}.ncard := by
  classical
  have hT : {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j] y = z ∧ aeval y Δ ≠ 0}.Finite :=
    (S.sMembership j z).subset fun y hy => ⟨hy.1, hy.2.1⟩
  rw [Set.ncard_eq_toFinset_card _ hT, Set.ncard_eq_toFinset_card _ (S.sMembership (j + 1) z)]
  have hcard : ∀ w ∈ hT.toFinset, ((S.sMembership 1 w).toFinset).card = S.d ^ S.n := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    rw [← Set.ncard_eq_toFinset_card _ (S.sMembership 1 w)]
    exact hfull Ω w hw.1 hw.2.2
  calc S.d ^ S.n * hT.toFinset.card
      = ∑ w ∈ hT.toFinset, ((S.sMembership 1 w).toFinset).card := by
        rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (hT.toFinset.biUnion fun w => (S.sMembership 1 w).toFinset).card := by
        rw [Finset.card_biUnion]
        intro w _ w' _ hNeInProof
        rw [Function.onFun, Finset.disjoint_left]
        intro y hy hy'
        simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hy hy'
        exact hNeInProof (hy.2.symm.trans hy'.2)
    _ ≤ _ := by
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hy ⊢
        obtain ⟨w, hw, hy1, hy2⟩ := hy
        refine ⟨hy1, ?_⟩
        rw [Function.iterate_one] at hy2
        rw [Function.iterate_succ_apply, hy2]
        exact hw.2.1

theorem subringIdentity_38 (P : S.R) (z : S.ι → Ω) (j : ℕ) :
    {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j] y = z}.ncard =
    {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j] y = z ∧ aeval y P ≠ 0}.ncard +
      {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j] y = z ∧ aeval y P = 0}.ncard := by
  have hd : Disjoint {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j] y = z ∧ aeval y P ≠ 0}
      {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j] y = z ∧ aeval y P = 0} := by
    rw [Set.disjoint_left]
    intro y h1 h2
    exact h1.2.2 h2.2.2
  rw [← Set.ncard_union_eq hd ((S.sMembership j z).subset fun y hy => ⟨hy.1, hy.2.1⟩)
    ((S.sMembership j z).subset fun y hy => ⟨hy.1, hy.2.1⟩)]
  congr 1
  ext y
  simp only [Set.mem_union, Set.mem_setOf_eq]
  by_cases h : aeval y P = 0 <;> simp [h]

theorem aevalNeSubring {g : S.R} (hg : g ∉ S.I) : ∃ g' ∉ S.I, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (z : S.ι → Ω) (i : ℕ), S.subringInProof_3 z → aeval z g' ≠ 0 →
      S.d ^ (i * S.n) ≤ 2 * {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[i] y = z ∧ aeval y g ≠ 0}.ncard := by
  classical
  obtain ⟨Δ, hΔ, hfull, -, -⟩ := S.existsIsAlgClosedSubring hS
  obtain ⟨C1, hcomapImpl⟩ := S.subringLePow_3 hΔ
  obtain ⟨C2Impl, submoduleMatrix_8⟩ := S.subringLePow_3 hg
  have hθ : Δ * g ∉ S.I := fun h => (S.prime.mem_or_mem h).elim hΔ hg
  choose G hG using fun l => S.aevalDistinct_35 hS l (Δ * g)
  set m := 2 * C1 + C2Impl + 1 with hm
  refine ⟨∏ l ∈ Finset.range m, G l, ?_, ?_⟩
  · intro hI
    obtain ⟨hValuePos_44, _, _, y0Impl, hy0, -⟩ := S.appIdentity_2
    let z : S.ι → AlgebraicClosure hValuePos_44 := algebraMap hValuePos_44 (AlgebraicClosure hValuePos_44) ∘ y0Impl
    have hz : colLeSpan k z = S.I := by
      have hSubtypeDistinct_2 : colLeSpan k y0Impl = S.I := hy0
      rw [← hSubtypeDistinct_2]
      ext P
      simp only [colLeSpan, RingHom.mem_ker, z]
      exact (MvPolynomial.aeval_algebraMap_eq_zero_iff_of_injective (R := k) (A := hValuePos_44)
        (B := AlgebraicClosure hValuePos_44) (h := (algebraMap hValuePos_44 (AlgebraicClosure hValuePos_44)).injective))
    have h0 : aeval z (∏ l ∈ Finset.range m, G l) = 0 := by
      have : (∏ l ∈ Finset.range m, G l) ∈ colLeSpan k z := by rw [hz]; exact hI
      exact RingHom.mem_ker.mp this
    rw [map_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨l, -, hl⟩ := h0
    refine ((hG l (AlgebraicClosure hValuePos_44) z hz.ge).mpr fun y hy hyz => ?_) hl
    have hgy : colLeSpan k y = S.I := (S.generalPositionIff_4 hS hy l).mp (by rw [hyz]; exact hz)
    intro h
    have hmem : Δ * g ∈ colLeSpan k y := RingHom.mem_ker.mpr h
    rw [hgy] at hmem
    exact hθ hmem
  · intro Ω _ _ _ z i hz hg'
    rw [map_prod, Finset.prod_ne_zero_iff] at hg'
    have finsuppSingle_53 : ∀ j < m, ∀ y, S.subringInProof_3 y → S.eNNRealIdentity^[j] y = z → aeval y Δ ≠ 0 ∧ aeval y g ≠ 0 := by
      intro j hj y hy hyz
      have := (hG j Ω z hz).mp (hg' j (Finset.mem_range.mpr hj)) y hy hyz
      rw [map_mul] at this
      exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
    have hallImpl : ∀ (P : S.R) j, (∀ y, S.subringInProof_3 y → S.eNNRealIdentity^[j] y = z → aeval y P ≠ 0) →
        {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j] y = z ∧ aeval y P ≠ 0} = {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j] y = z} := by
      intro P j h
      ext y
      exact ⟨fun h' => ⟨h'.1, h'.2.1⟩, fun h' => ⟨h'.1, h'.2, h y h'.1 h'.2⟩⟩
    have hd2Impl : (2 : ℝ) ≤ S.d := by exact_mod_cast S.two_le
    have hd0Impl : (0 : ℝ) < S.d := by linarith
    set r : ℝ := (S.d : ℝ)⁻¹ with hr
    have hr0 : 0 ≤ r := inv_nonneg.mpr hd0Impl.le
    have hAddNeZero : 2 * r ≤ 1 := by
      rw [hr, ← div_eq_mul_inv, div_le_one hd0Impl]
      exact hd2Impl
    have primeInProof_32 : ∀ j : ℕ, (S.d : ℝ) ^ j * r ^ j = 1 := fun j => by
      rw [← mul_pow, hr, mul_inv_cancel₀ hd0Impl.ne', one_pow]
    have hX : ∀ j : ℕ, (S.d : ℝ) ^ ((j + 1) * S.n) = (S.d : ℝ) ^ S.n * (S.d : ℝ) ^ (j * S.n) := by
      intro j
      rw [add_mul, one_mul, pow_add, mul_comm]
    have hUnivGtGood : ∀ (P : S.R) (C : ℕ),
        (∀ (u : ℕ), {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[u] y = z ∧ aeval y P = 0}.ncard * S.d ^ u ≤
          C * S.d ^ (u * S.n)) → ∀ j : ℕ,
        ({y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j] y = z ∧ aeval y P = 0}.ncard : ℝ) ≤
          C * (S.d : ℝ) ^ (j * S.n) * r ^ j := by
      intro P C hC j
      have h1 : ({y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j] y = z ∧ aeval y P = 0}.ncard : ℝ) * (S.d : ℝ) ^ j ≤
          C * (S.d : ℝ) ^ (j * S.n) := by exact_mod_cast hC j
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 j)
      rw [mul_assoc, primeInProof_32, mul_one] at h2
      exact h2
    have hb1 := hUnivGtGood Δ C1 fun u => hcomapImpl Ω u z
    have hb2 := hUnivGtGood g C2Impl fun u => submoduleMatrix_8 Ω u z
    have hstepImpl : ∀ j : ℕ, (S.d : ℝ) ^ S.n * ({y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j] y = z}.ncard -
        {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j] y = z ∧ aeval y Δ = 0}.ncard : ℝ) ≤
          {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j + 1] y = z}.ncard := by
      intro j
      have h1 := S.subringBound_28 hS hfull z j
      have h2 := S.subringIdentity_38 hS Δ z j
      have h3 : (S.d : ℝ) ^ S.n * ({y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j] y = z ∧ aeval y Δ ≠ 0}.ncard : ℝ) ≤
          {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j + 1] y = z}.ncard := by exact_mod_cast h1
      have h4 : ({y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j] y = z}.ncard : ℝ) =
          {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j] y = z ∧ aeval y Δ ≠ 0}.ncard +
            {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j] y = z ∧ aeval y Δ = 0}.ncard := by exact_mod_cast h2
      rw [h4, add_sub_cancel_right]
      exact h3
    have hlowImpl : ∀ j ≤ m, S.d ^ (j * S.n) ≤ {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j] y = z}.ncard := by
      intro j
      induction j with
      | zero =>
        intro _
        have : {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[0] y = z} = {z} := by
          ext y
          simp only [Function.iterate_zero, id, Set.mem_setOf_eq, Set.mem_singleton_iff]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hz, h⟩⟩
        rw [this, Set.ncard_singleton, zero_mul, pow_zero]
      | succ j ih =>
        intro hj
        have h1 := S.subringBound_28 hS hfull z j
        rw [hallImpl Δ j fun y hy hyz => (finsuppSingle_53 j (by omega) y hy hyz).1] at h1
        calc S.d ^ ((j + 1) * S.n) = S.d ^ S.n * S.d ^ (j * S.n) := by
              rw [add_mul, one_mul, pow_add, mul_comm]
          _ ≤ S.d ^ S.n * {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[j] y = z}.ncard :=
              Nat.mul_le_mul_left _ (ih (by omega))
          _ ≤ _ := h1
    have hAddBound_17 : ∀ t : ℕ,
        (S.d : ℝ) ^ ((m + t) * S.n) * (1 - 2 * C1 * r ^ m + 2 * C1 * r ^ (m + t)) ≤
        {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[m + t] y = z}.ncard := by
      intro t
      induction t with
      | zero =>
        have := hlowImpl m le_rfl
        rw [add_zero]
        have h' : ((S.d ^ (m * S.n) : ℕ) : ℝ) ≤ {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[m] y = z}.ncard := by
          exact_mod_cast this
        push_cast at h'
        linarith
      | succ t ih =>
        have hs := hstepImpl (m + t)
        have hb := hb1 (m + t)
        rw [← add_assoc, hX, pow_succ r (m + t)]
        have hDn : (0 : ℝ) ≤ (S.d : ℝ) ^ S.n := pow_nonneg hd0Impl.le _
        have hValuePos_32 : (0 : ℝ) ≤ (S.d : ℝ) ^ ((m + t) * S.n) := pow_nonneg hd0Impl.le _
        have e1 := mul_le_mul_of_nonneg_left ih hDn
        have e2 := mul_le_mul_of_nonneg_left hb hDn
        have e3Impl := mul_le_mul_of_nonneg_left hAddNeZero
          (mul_nonneg (mul_nonneg (mul_nonneg hDn hValuePos_32) (Nat.cast_nonneg C1))
            (pow_nonneg hr0 (m + t)))
        nlinarith [e1, e2, e3Impl, hs]
    have hmainImpl : (S.d : ℝ) ^ (i * S.n) ≤
        2 * {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[i] y = z ∧ aeval y g ≠ 0}.ncard := by
      have hspImpl : ({y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[i] y = z}.ncard : ℝ) =
          {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[i] y = z ∧ aeval y g ≠ 0}.ncard +
            {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[i] y = z ∧ aeval y g = 0}.ncard := by
        exact_mod_cast S.subringIdentity_38 hS g z i
      have hValuePos_32 : (0 : ℝ) ≤ (S.d : ℝ) ^ (i * S.n) := pow_nonneg hd0Impl.le _
      rcases lt_or_ge i m with hi | hi
      · rw [hallImpl g i fun y hy hyz => (finsuppSingle_53 i hi y hy hyz).2]
        have : ((S.d ^ (i * S.n) : ℕ) : ℝ) ≤ {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[i] y = z}.ncard := by
          exact_mod_cast hlowImpl i hi.le
        push_cast at this
        linarith
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
        have h1 := hAddBound_17 t
        have h2 := hb2 (m + t)
        have hrm : r ^ (m + t) ≤ r ^ m := pow_le_pow_of_le_one hr0 (by linarith) (by omega)
        have hPowEqPowNonneg_2 : 0 ≤ r ^ (m + t) := pow_nonneg hr0 _
        have hK : (2 * (2 * C1 + C2Impl) : ℝ) ≤ (S.d : ℝ) ^ m := by
          have hMulLtN : (2 : ℝ) ^ m ≤ (S.d : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) hd2Impl m
          have hlt : (2 * C1 + C2Impl : ℕ) < 2 ^ (2 * C1 + C2Impl) := Nat.lt_two_pow_self
          have hlt' : ((2 * C1 + C2Impl : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * C1 + C2Impl) := by exact_mod_cast hlt
          have : (2 : ℝ) ^ m = 2 * 2 ^ (2 * C1 + C2Impl) := by rw [hm, pow_succ, mul_comm]
          push_cast at hlt'
          nlinarith
        have hKr := mul_le_mul_of_nonneg_right hK (pow_nonneg hr0 m)
        rw [primeInProof_32] at hKr
        have f1 := mul_le_mul_of_nonneg_left hrm (mul_nonneg (Nat.cast_nonneg C2Impl) hValuePos_32)
        have f2 := mul_le_mul_of_nonneg_left hKr hValuePos_32
        have f3Impl := mul_nonneg (mul_nonneg hValuePos_32 (Nat.cast_nonneg C1)) hPowEqPowNonneg_2
        nlinarith [f1, f2, f3Impl, h1, h2, hspImpl]
    exact_mod_cast hmainImpl
theorem aevalMemO_17 {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω} (hy : ∀ i, y i ∈ O)
    (P : S.R) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

theorem valuationLtOne_149 {O : ValuationSubring Ω} {a b c : Ω} (h₁ : O.valuation (a - b) < 1)
    (h₂ : O.valuation (c - b) < 1) : O.valuation (a - c) < 1 := by
  have : a - c = (a - b) - (c - b) := by ring
  rw [this]
  exact Valuation.map_sub_lt _ h₁ h₂

theorem valuationLtOne_132 {O : ValuationSubring Ω} (hO : Over k O) {y y' : S.ι → Ω}
    (hy : ∀ i, y i ∈ O) (hc : ∀ i, O.valuation (y' i - y i) < 1) (P : S.R) :
    O.valuation (aeval y' P - aeval y P) < 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have : aeval y' (p + q) - aeval y (p + q) =
        (aeval y' p - aeval y p) + (aeval y' q - aeval y q) := by
      simp only [map_add]; ring
    rw [this]
    exact Valuation.map_add_lt _ hp hq
  | mul_X p i hp =>
    have hy' : O.valuation (y' i) ≤ 1 := by
      have : y' i = (y' i - y i) + y i := by ring
      rw [this]
      exact (O.valuation_le_one_iff _).2 (add_mem (O.mem_of_valuation_le_one _ (hc i).le) (hy i))
    have hp1 : O.valuation (aeval y p) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (S.aevalMemO_17 hS hO hy p)
    have : aeval y' (p * X i) - aeval y (p * X i) =
        (aeval y' p - aeval y p) * y' i + aeval y p * (y' i - y i) := by
      simp only [map_mul, aeval_X]; ring
    rw [this]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hy') hp
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hp1) (hc i)

theorem addMemMemOfValuationLeOne {O : ValuationSubring Ω} {y y' : S.ι → Ω} {D : Ideal S.R} (h : OverValuationCondition O y D)
    (hc : ∀ i, O.valuation (y' i - y i) < 1) : OverValuationCondition O y' D := by
  obtain ⟨hO, hy, hD⟩ := h
  refine ⟨hO, fun i => ?_, fun P => ?_⟩
  · have : y' i = (y' i - y i) + y i := by ring
    rw [this]
    exact add_mem (O.mem_of_valuation_le_one _ (hc i).le) (hy i)
  · have hd := S.valuationLtOne_132 hS hO hy hc P
    rw [hD P]
    constructor
    · intro h1
      have : aeval y' P = (aeval y' P - aeval y P) + aeval y P := by ring
      rw [this]
      exact Valuation.map_add_lt _ hd h1
    · intro h1
      have : aeval y P = aeval y' P - (aeval y' P - aeval y P) := by ring
      rw [this]
      exact Valuation.map_sub_lt _ h1 hd

theorem pushInProof_22 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : OverValuationCondition O y D) :
    OverValuationCondition O (S.eNNRealIdentity y) (S.push D) := by
  obtain ⟨hO, hy, hD⟩ := h
  refine ⟨hO, fun i => S.aevalMemO_17 hS hO hy (S.F i), fun P => ?_⟩
  rw [push, Ideal.mem_comap, hD, aeval_bind₁]
  rfl

theorem pushInProof_15 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : OverValuationCondition O y D)
    (n : ℕ) : OverValuationCondition O (S.eNNRealIdentity^[n] y) (S.push^[n] D) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact S.pushInProof_22 hS ih

theorem valuationLtOne_181 {O : ValuationSubring Ω} {y y' : S.ι → Ω} {D : Ideal S.R} (h : OverValuationCondition O y D)
    (hc : ∀ i, O.valuation (y' i - y i) < 1) (n : ℕ) :
    ∀ i, O.valuation (S.eNNRealIdentity^[n] y' i - S.eNNRealIdentity^[n] y i) < 1 := by
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨hO, hy, -⟩ := S.pushInProof_15 hS h n
    exact S.valuationLtOne_132 hS hO hy ih (S.F i)

theorem subringInProof_391 {y : S.ι → Ω} (h : S.subringInProof_3 y) (n : ℕ) : S.subringInProof_3 (S.eNNRealIdentity^[n] y) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.eNNRealIdentity

theorem generalPositionIff_3 {y : S.ι → Ω} (h : S.subringInProof_3 y) (n : ℕ) : S.GeneralPositionImpl (S.eNNRealIdentity^[n] y) ↔ S.GeneralPositionImpl y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', S.generalPositionIff (S.subringInProof_391 hS h n), ih]

theorem locInProof_29 {l l' e e' : ℕ} {D : Ideal S.R} (h : S.Loc l D e) (h' : S.Loc l' (S.push^[l] D) e') :
    S.Loc (l + l') D (e * e') := by
  intro Ω _ _ _ y O hy hc
  have subringInProof_508 : S.subringInProof_3 y := hy.ge
  have hGeneralPositionIdentity_2 : S.GeneralPositionImpl (S.eNNRealIdentity^[l] y) := (S.generalPositionIff_3 hS subringInProof_508 l).2 hy
  have hzcImpl : OverValuationCondition O (S.eNNRealIdentity^[l] y) (S.push^[l] D) := S.pushInProof_15 hS hc l
  have hB := h' Ω (S.eNNRealIdentity^[l] y) O hGeneralPositionIdentity_2 hzcImpl
  obtain ⟨hO, hyO, hD⟩ := hc
  have hFinrankIdentity_6 : (S.isOpenMemTarget O (l + l') y).Finite := by
    refine (S.sMembership (l + l') (S.eNNRealIdentity^[l + l'] y)).subset fun y' hy' => ?_
    simp only [isOpenMemTarget, Set.mem_ofPred_eq] at hy' ⊢
    exact ⟨hy'.1, hy'.2.1⟩
  have hCardinalIdentity : (S.isOpenMemTarget O l' (S.eNNRealIdentity^[l] y)).Finite := by
    refine (S.sMembership l' (S.eNNRealIdentity^[l'] (S.eNNRealIdentity^[l] y))).subset fun y' hy' => ?_
    simp only [isOpenMemTarget, Set.mem_ofPred_eq] at hy' ⊢
    exact ⟨hy'.1, hy'.2.1⟩
  have hiterImpl : ∀ x : S.ι → Ω, S.eNNRealIdentity^[l + l'] x = S.eNNRealIdentity^[l'] (S.eNNRealIdentity^[l] x) := fun x => by
    rw [add_comm, Function.iterate_add_apply]
  classical
  rw [Set.ncard_eq_toFinset_card _ hFinrankIdentity_6,
    Finset.card_eq_sum_card_fiberwise (f := S.eNNRealIdentity^[l]) (t := hCardinalIdentity.toFinset)]
  · rw [Finset.sum_const_nat (m := e), ← Set.ncard_eq_toFinset_card _ hCardinalIdentity, hB, mul_comm]
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    simp only [isOpenMemTarget, Set.mem_ofPred_eq] at hw
    obtain ⟨hw1, hw2Impl, hPowIdentity_11⟩ := hw
    have hGeneralPositionEqBy : S.GeneralPositionImpl w := by
      rw [← S.generalPositionIff_3 hS hw1 l', hw2Impl]
      exact (S.generalPositionIff_3 hS (S.subringInProof_391 hS subringInProof_508 l) l').2 hGeneralPositionIdentity_2
    obtain ⟨y'', hYInProof_10, hYInProof_12, hYInProof_6⟩ := S.subringEqValuation l hGeneralPositionEqBy O hO y hyO
      (fun P hP => by
        have : aeval y P = 0 := by
          have hP' : P ∈ colLeSpan k y := hy.ge hP
          exact hP'
        rw [this, map_zero]; exact zero_lt_one)
      (fun i => by rw [Valuation.map_sub_swap]; exact hPowIdentity_11 i)
    have hGeneralPositionIdentity : S.GeneralPositionImpl y'' := (S.generalPositionIff_3 hS hYInProof_10 l).1 (hYInProof_12 ▸ hGeneralPositionEqBy)
    have hYIdentity_6 : OverValuationCondition O y'' D := S.addMemMemOfValuationLeOne hS ⟨hO, hyO, hD⟩ hYInProof_6
    have hL := h Ω y'' O hGeneralPositionIdentity hYIdentity_6
    rw [← hL, ← Set.ncard_coe_finset]
    congr 1
    ext y'
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, isOpenMemTarget, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, -, h3⟩, h4⟩
      exact ⟨h1, h4.trans hYInProof_12.symm, fun i => S.valuationLtOne_149 hS (h3 i) (hYInProof_6 i)⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, ?_, fun i => ?_⟩, h2.trans hYInProof_12⟩
      · rw [hiterImpl, hiterImpl, h2, hYInProof_12, hw2Impl]
      · have : y' i - y i = (y' i - y'' i) + (y'' i - y i) := by ring
        rw [this]
        exact Valuation.map_add_lt _ (h3 i) (hYInProof_6 i)
  · intro y' hy'
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hy' ⊢
    simp only [isOpenMemTarget, Set.mem_ofPred_eq] at hy' ⊢
    obtain ⟨h1, h2, h3⟩ := hy'
    refine ⟨S.subringInProof_391 hS h1 l, ?_, S.valuationLtOne_181 hS ⟨hO, hyO, hD⟩ h3 l⟩
    rw [← hiterImpl, ← hiterImpl, h2]
omit hS in
theorem valuationIff_70 {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [← A.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hx), inv_inv]
    simp [hx]

omit hS in
theorem existsValuationSubring_3 (O : ValuationSubring Ω) {K : Type} [Field K] (ρ : O →+* K)
    (hρ : ∀ a : O, ρ a = 0 ↔ O.valuation (a : Ω) < 1) (InjOnSubmoduleCondition : ValuationSubring K) :
    ∃ O' : ValuationSubring Ω, O' ≤ O ∧ ∀ a : O, ((a : Ω) ∈ O' ↔ ρ a ∈ InjOnSubmoduleCondition) := by
  have hmem : ∀ a : O, ((a : Ω) ∈ (InjOnSubmoduleCondition.toSubring.comap ρ).map O.subtype ↔ ρ a ∈ InjOnSubmoduleCondition) := by
    intro a
    constructor
    · rintro ⟨b, hb, hba⟩
      have : b = a := Subtype.ext hba
      subst this
      exact hb
    · intro ha
      exact ⟨a, ha, rfl⟩
  have hzeroImpl : ∀ a : O, (a : Ω)⁻¹ ∉ O → ρ a = 0 := fun a ha =>
    (hρ a).2 ((valuationIff_70 O a).2 (Or.inr ha))
  refine ⟨{ toSubring := (InjOnSubmoduleCondition.toSubring.comap ρ).map O.subtype, mem_or_inv_mem' := ?_ }, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ O
    · by_cases hx' : x⁻¹ ∈ O
      · by_cases h0 : x = 0
        · left
          subst h0
          exact (InjOnSubmoduleCondition.toSubring.comap ρ).map O.subtype |>.zero_mem
        · rcases InjOnSubmoduleCondition.mem_or_inv_mem (ρ ⟨x, hx⟩) with h | h
          · left
            exact (hmem ⟨x, hx⟩).2 h
          · right
            refine (hmem ⟨x⁻¹, hx'⟩).2 ?_
            have hm : ρ ⟨x, hx⟩ * ρ ⟨x⁻¹, hx'⟩ = 1 := by
              rw [← map_mul, ← map_one ρ]
              congr 1
              exact Subtype.ext (mul_inv_cancel₀ h0)
            rwa [eq_inv_of_mul_eq_one_right hm]
      · left
        refine (hmem ⟨x, hx⟩).2 ?_
        rw [hzeroImpl ⟨x, hx⟩ hx']
        exact InjOnSubmoduleCondition.zero_mem
    · right
      have hx' : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
      refine (hmem ⟨x⁻¹, hx'⟩).2 ?_
      rw [hzeroImpl ⟨x⁻¹, hx'⟩ (by simpa using hx)]
      exact InjOnSubmoduleCondition.zero_mem
  · rintro x ⟨b, -, rfl⟩
    exact b.2
  · exact hmem

omit hS in
theorem valuationIff_93 (O O' : ValuationSubring Ω) {K : Type} [Field K] (ρ : O →+* K)
    (hρ : ∀ a : O, ρ a = 0 ↔ O.valuation (a : Ω) < 1) (InjOnSubmoduleCondition : ValuationSubring K) (hle : O' ≤ O)
    (hmem : ∀ a : O, ((a : Ω) ∈ O' ↔ ρ a ∈ InjOnSubmoduleCondition)) (a : O) :
    O'.valuation (a : Ω) < 1 ↔ InjOnSubmoduleCondition.valuation (ρ a) < 1 := by
  rw [valuationIff_70, valuationIff_70]
  by_cases hb : (a : Ω)⁻¹ ∈ O
  · by_cases h0 : (a : Ω) = 0
    · have : a = 0 := Subtype.ext h0
      simp [this]
    · have hm : ρ a * ρ ⟨_, hb⟩ = 1 := by
        rw [← map_mul, ← map_one ρ]
        congr 1
        exact Subtype.ext (mul_inv_cancel₀ h0)
      have hNeInProof : ρ a ≠ 0 := left_ne_zero_of_mul_eq_one hm
      rw [← eq_inv_of_mul_eq_one_right hm, ← hmem ⟨_, hb⟩]
      simp [h0, hNeInProof]
  · have h1 : ρ a = 0 := (hρ a).2 ((valuationIff_70 O a).2 (Or.inr hb))
    simp only [h1, true_or, iff_true]
    exact Or.inr fun h => hb (hle h)


theorem locBound_2 {l e e' : ℕ} {D D' : Ideal S.R} (hD : D.IsPrime) (hD' : D'.IsPrime) (hI : S.I ≤ D) (hle : D ≤ D')
    (h : S.Loc l D e) (h' : S.Loc l D' e') : e ≤ e' := by
  obtain ⟨Ω, _, _, _, y, hy⟩ := ValuationHeightToolkit.D.valuationIdentity_4 (k := k) S.prime
  have hgen : S.GeneralPositionImpl y := hy
  obtain ⟨O, hO⟩ := ValuationHeightToolkit.D.isMaximalIffAlgebraMap y hD (hy ▸ hI)
  obtain ⟨K, _, _, ρ, -, hc, hz, hac⟩ := ValuationHeightToolkit.D.existsPresheafStalk O hO.1
  have : IsAlgClosed K := hac ‹_›
  let c : k →+* O := (algebraMap k Ω).codRestrict O hO.1
  let ψ : S.R →+* O := MvPolynomial.eval₂Hom c fun i => ⟨y i, hO.2.1 i⟩
  let yb : S.ι → K := fun i => ρ ⟨y i, hO.2.1 i⟩
  have hψ : ∀ P : S.R, ((ψ P : O) : Ω) = aeval y P := by
    intro P
    have : O.subtype.comp ψ = (aeval y : S.R →ₐ[k] Ω).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, ψ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C]
        rfl
      · intro i
        simp only [RingHom.comp_apply, ψ, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X]
        rfl
    exact congrArg (fun f : S.R →+* Ω => f P) this
  have hAevalIdentity_83 : ∀ P : S.R, ρ (ψ P) = aeval yb P := by
    intro P
    have : ρ.comp ψ = (aeval yb : S.R →ₐ[k] K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, ψ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C]
        exact hc r
      · intro i
        simp [ψ, yb]
    exact congrArg (fun f : S.R →+* K => f P) this
  have hyb : colLeSpan k yb = D := by
    ext P
    simp only [colLeSpan, RingHom.mem_ker]
    rw [← hAevalIdentity_83, hz, hψ]
    exact ((hO.2.2 P)).symm
  obtain ⟨InjOnSubmoduleCondition, hOSubsetK⟩ := ValuationHeightToolkit.D.isMaximalIffAlgebraMap yb hD' (hyb ▸ hle)
  obtain ⟨O', hMinimalPeriod_15, hMinimalPeriod_18⟩ := existsValuationSubring_3 O ρ hz InjOnSubmoduleCondition
  have hO' : OverValuationCondition O' y D' := by
    refine ⟨fun r => (hMinimalPeriod_18 ⟨_, hO.1 r⟩).2 ?_, fun i => (hMinimalPeriod_18 ⟨_, hO.2.1 i⟩).2 (hOSubsetK.2.1 i), ?_⟩
    · have := hc r
      rw [this]
      exact hOSubsetK.1 r
    · intro P
      rw [← hψ, valuationIff_93 O O' ρ hz InjOnSubmoduleCondition hMinimalPeriod_15 hMinimalPeriod_18, hAevalIdentity_83]
      exact hOSubsetK.2.2 P
  rw [← h Ω y O hgen hO, ← h' Ω y O' hgen hO']
  refine Set.ncard_le_ncard ?_ ((S.sMembership l (S.eNNRealIdentity^[l] y)).subset ?_)
  · rintro y' ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i => ?_⟩
    have h4 := (valuationIff_70 O _).1 (h3 i)
    exact (valuationIff_70 O' _).2 (h4.imp id fun h hm => h (hMinimalPeriod_15 hm))
  · rintro y' ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
theorem subringEqLoc [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.subringInProof_3 z) : ∃ y e, S.subringInProof_3 y ∧ S.eNNRealIdentity^[l] y = z ∧
    S.Loc l (colLeSpan k y) e ∧ S.d ^ (l * S.n) ≤ e * {y | S.subringInProof_3 y ∧ S.eNNRealIdentity^[l] y = z}.ncard := by
  classical
  set s := (S.sMembership l z).toFinset with hs
  let eyImpl : (S.ι → Ω) → ℕ := fun y => if h : S.subringInProof_3 y then
    Classical.choose (S.algebraMapMemPolynomial hS l (RingHom.ker_isPrime _) h) else 0
  have hValueNonneg_46 : ∀ y, S.subringInProof_3 y → S.Loc l (colLeSpan k y) (eyImpl y) := by
    intro y hy
    have := Classical.choose_spec (S.algebraMapMemPolynomial hS l (RingHom.ker_isPrime _) hy)
    simp only [eyImpl, hy, ↓reduceDIte]
    exact this.2.2.1
  obtain ⟨χ, hOptionEquivLeftEqBy, hHasFDerivAtEqDifferentiableAt, hχ⟩ := S.aevalEqSMembership hS l 0
  have hmapImpl := hχ Ω z eyImpl hz (fun y hy _ => hValueNonneg_46 y hy)
  have hsum : ∑ y ∈ s, eyImpl y = S.d ^ (l * S.n) := by
    have h1 := congrArg Polynomial.natDegree hmapImpl
    rw [hOptionEquivLeftEqBy.natDegree_map, hHasFDerivAtEqDifferentiableAt] at h1
    simp only [map_zero, sub_zero, Finset.prod_pow_eq_pow_sum,
      Polynomial.natDegree_X_pow] at h1
    rw [← hs] at h1
    exact h1.symm
  have hpos : 0 < S.d ^ (l * S.n) := pow_pos (by have := S.two_le; omega) _
  have hNeInProof : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    rw [h, Finset.sum_empty] at hsum
    omega
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image s eyImpl hNeInProof
  have hy' : S.subringInProof_3 y ∧ S.eNNRealIdentity^[l] y = z := by simpa [hs] using hy
  refine ⟨y, eyImpl y, hy'.1, hy'.2, hValueNonneg_46 y hy'.1, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ (S.sMembership l z), ← hs, ← hsum, mul_comm]
  calc ∑ y ∈ s, eyImpl y ≤ ∑ _y ∈ s, eyImpl y := Finset.sum_le_sum hmax
    _ = s.card * eyImpl y := by rw [Finset.sum_const, smul_eq_mul]
omit hS in
theorem subringIffGeneralPosition_2 {y : S.ι → Ω} (h : S.subringInProof_3 y) (l : ℕ) : S.subringInProof_3 (S.eNNRealIdentity^[l] y) ∧ (S.GeneralPositionImpl (S.eNNRealIdentity^[l] y) ↔ S.GeneralPositionImpl y) := by
  induction l with
  | zero => exact ⟨h, Iff.rfl⟩
  | succ l ih => rw [Function.iterate_succ_apply']; exact ⟨ih.1.eNNRealIdentity, (S.generalPositionIff ih.1).trans ih.2⟩
theorem existsIdealIsPrime_3 {l e : ℕ} {D : Ideal S.R} (hD : D.IsPrime) (hI : S.I ≤ D) (h : S.Loc l D e) :
    ∃ ρ ∉ D, ∀ D' : Ideal S.R, D'.IsPrime → D ≤ D' → ρ ∉ D' → S.Loc l D' e := by
  classical
  obtain ⟨K, _, _, _, z₀, rfl⟩ := ValuationHeightToolkit.D.valuationIdentity_4 hD
  obtain ⟨c, hc⟩ := ValuationHeightToolkit.D.cardNeOne (k := k) _ (S.sMembership l (S.eNNRealIdentity^[l] z₀))
  obtain ⟨χ, -, -, hχ⟩ := S.aevalEqSMembership hS l (∑ i, C (c i) * X i)
  obtain ⟨G, hG⟩ := aLeCard.submoduleIdentity_45 S l
  have hθ : ∀ y : S.ι → K, aeval y (∑ i, C (c i) * X i : S.R) = ∑ i, c i • y i := fun y => by simp [Algebra.smul_def]
  generalize (∑ i, C (c i) * X i : S.R) = θ at hχ hθ
  have key : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : S.ι → Ω) (e' : ℕ), S.subringInProof_3 y →
      S.Loc l (colLeSpan k y) e' → ∃ ν : Polynomial Ω, aeval y (((χ.map (aeval G : S.R →ₐ[k] S.R).toRingHom).comp
        (Polynomial.X + Polynomial.C θ)).coeff e) = (Polynomial.X ^ e' * ν).coeff e ∧
        ((∀ y', S.subringInProof_3 y' → S.eNNRealIdentity^[l] y' = S.eNNRealIdentity^[l] y → aeval y θ = aeval y' θ → y' = y) → ν.coeff 0 ≠ 0) := by
    intro Ω _ _ _ y e' hy h'
    choose! e₁ he₁ using fun (y' : S.ι → Ω) (h : S.subringInProof_3 y') => S.algebraMapMemPolynomial hS l (D := colLeSpan k y') (RingHom.ker_isPrime _) h
    obtain rfl := (he₁ y hy).2.2.2 e' h'
    have h1 := hχ Ω _ e₁ (S.subringIffGeneralPosition_2 hy l).1 fun y' h _ => (he₁ y' h).2.2.1
    have h2 : (aeval y : S.R →ₐ[k] Ω).toRingHom.comp (aeval G : S.R →ₐ[k] S.R).toRingHom =
        (aeval (S.eNNRealIdentity^[l] y) : S.R →ₐ[k] Ω).toRingHom := RingHom.ext fun P => by
      rw [← hG Ω y]
      exact comp_aeval_apply (f := G) (aeval y : S.R →ₐ[k] Ω) P
    refine ⟨∏ y' ∈ (S.sMembership l (S.eNNRealIdentity^[l] y)).toFinset.erase y,
      ((Polynomial.X - Polynomial.C (aeval y' θ)) ^ e₁ y').comp (Polynomial.X + Polynomial.C (aeval y θ)), ?_, fun hs => ?_⟩
    · refine (Polynomial.coeff_map (aeval y : S.R →ₐ[k] Ω).toRingHom e).symm.trans (congrArg (fun p : Polynomial Ω => p.coeff e) ?_)
      have h3 : (Polynomial.X + Polynomial.C θ).map (aeval y : S.R →ₐ[k] Ω).toRingHom =
          Polynomial.X + Polynomial.C (aeval y θ) := by rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]; rfl
      rw [Polynomial.map_comp, Polynomial.map_map, h2, h1, h3, Polynomial.prod_comp,
        ← Finset.mul_prod_erase _ _ (((S.sMembership l (S.eNNRealIdentity^[l] y)).mem_toFinset (a := y)).2 ⟨hy, rfl⟩),
        Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun y' hy' e => ?_
      obtain ⟨a1, a2⟩ := Finset.mem_erase.1 hy'
      obtain ⟨a3, a4Impl⟩ := (Set.Finite.mem_toFinset _).1 a2
      rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, zero_add] at e
      exact a1 (hs y' a3 a4Impl (sub_eq_zero.1 (pow_eq_zero_iff'.1 e).1))
  refine ⟨((χ.map (aeval G : S.R →ₐ[k] S.R).toRingHom).comp (Polynomial.X + Polynomial.C θ)).coeff e, fun hm => ?_,
    fun D' hD' hle hρ => ?_⟩
  · obtain ⟨ν, n1, n2Impl⟩ := key K z₀ e hI h
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at n1
    exact n2Impl (fun y' a b c => hc ⟨a, b⟩ ⟨hI, rfl⟩ ((hθ y').symm.trans (c.symm.trans (hθ z₀)))) (n1.symm.trans hm)
  · obtain ⟨K', _, _, _, z, rfl⟩ := ValuationHeightToolkit.D.valuationIdentity_4 hD'
    obtain ⟨e', -, -, heImpl, -⟩ := S.algebraMapMemPolynomial hS l hD' (hI.trans hle)
    obtain ⟨ν, n1, -⟩ := key K' z e' (hI.trans hle) heImpl
    rw [le_antisymm (S.locBound_2 hS hD hD' hI hle h heImpl) (not_lt.1 fun hlt => hρ (n1.trans ?_))]
    · exact heImpl
    · rw [Polynomial.coeff_X_pow_mul', ite_eq_right hlt.not_ge]

omit hS in
theorem placeIffAeval {y : S.ι → Ω} (hy : S.GeneralPositionImpl y) (ht : S.detIdentity_2 y = ⊤) {D} (hD : S.IsPrimeTrdegCondition D) {O : ValuationSubring Ω}
    (hc : OverValuationCondition O y D) : (∃ w : PlaceImpl k Ω, valuationSubringInProof_12 w = O) ∧ ∀ a, a ∈ O ↔ ∃ P Q : S.R, Q ∉ D ∧ a = aeval y P / aeval y Q := by
  refine aLeCard.placeIffMvPolynomial (by rw [show colLeSpan k y = S.I from hy]; exact S.normal) ht hc (hD.2.2.trans ?_)
  rw [← (S.gEqZero hy.ge).1 hy, algebraicIndependentEqZero, show adjoin k (Set.range y) = ⊤ from ht]
  exact topEquiv.trdeg_eq
omit hS [IsAlgClosed k] in
theorem detIdentityIdentity_25 {E : Type} [Field E] [Algebra k E] (φ : E →ₐ[k] Ω) (y : S.ι → E) : S.detIdentity_2 (φ ∘ y) = (S.detIdentity_2 y).map φ := by
  rw [detIdentity_2, detIdentity_2, adjoin_map, Set.range_comp]
omit hS in
theorem pushInProof_23 {D} (hD : S.IsPrimeTrdegCondition D) (l : ℕ) : S.IsPrimeTrdegCondition (S.push^[l] D) := by
  induction l with
  | zero => exact hD
  | succ l ih => rw [Function.iterate_succ_apply']; exact (S.pushIff_2 ih.1 ih.2.1).2 ih
theorem finiteDimensionalDetIdentity {y : S.ι → Ω} (hy : S.subringInProof_3 y) (ht : S.detIdentity_2 y = ⊤) (l : ℕ) :
    FiniteDimensional (S.detIdentity_2 (S.eNNRealIdentity^[l] y)) Ω ∧ Algebra.IsSeparable (S.detIdentity_2 (S.eNNRealIdentity^[l] y)) Ω := by
  have h1 : ∀ a ∈ Set.range y, IsSeparable (S.detIdentity_2 (S.eNNRealIdentity^[l] y)) a := by
    rintro _ ⟨i, rfl⟩; exact (S.isSeparableLePow hS hy l i).1
  have h2 : adjoin (S.detIdentity_2 (S.eNNRealIdentity^[l] y)) (Set.range y) = ⊤ := adjoin_eq_top_of_adjoin_eq_top k ht
  have h3 := finiteDimensional_adjoin fun a ha => (h1 a ha).isIntegral
  rw [h2] at h3
  exact ⟨topEquiv.toLinearEquiv.finiteDimensional, ⟨fun a => mem_separableClosure_iff.1
    ((h2.ge.trans (adjoin_le_iff.2 fun a ha => mem_separableClosure_iff.2 (h1 a ha))) (mem_top (x := a)))⟩⟩
theorem detIdentityIdentity_21 [IsAlgClosed Ω] {l e : ℕ} {y : S.ι → Ω} (hy : S.GeneralPositionImpl y) {D} (hI : S.I ≤ D) {O : ValuationSubring Ω}
    (hc : OverValuationCondition O y D) (h : S.Loc l D e) {K : Type} [Field K] [Algebra k K] [IsAlgClosed K] {r : Ω → K}
    (hr : aLeCard.ResCondition k O r) (hs : ∀ b, ∃ a ∈ O, r a = b) : 0 < (S.detIdentity_2 (S.eNNRealIdentity^[l] (r ∘ y))).relfinrank (S.detIdentity_2 (r ∘ y)) ∧
    {y' | S.subringInProof_3 y' ∧ S.eNNRealIdentity^[l] y' = S.eNNRealIdentity^[l] y ∧ OverValuationCondition O y' D}.ncard =
      e * (S.detIdentity_2 (S.eNNRealIdentity^[l] (r ∘ y))).relfinrank (S.detIdentity_2 (r ∘ y)) := by
  have h0 := hr.vEqLinearMap hc
  have hY : {b | colLeSpan k b = colLeSpan k (r ∘ y) ∧ S.eNNRealIdentity^[l] b = S.eNNRealIdentity^[l] (r ∘ y)}.Finite :=
    (S.sMembership l _).subset fun b hb => ⟨hI.trans (hb.1.trans h0).ge, hb.2⟩
  have hg := (S.subringIffGeneralPosition_2 hy.ge l).2.2 hy
  rw [← S.ncardEqFinrank hS (hI.trans h0.ge) l]
  refine ⟨(Set.ncard_pos hY).2 ⟨_, rfl, rfl⟩, aLeCard.ncardIdentity ((S.sMembership l _).subset fun b hb => ⟨hb.1, hb.2.1⟩) hY
    (fun y' => r ∘ y') (fun y' hy' => ⟨(hr.vEqLinearMap hy'.2.2).trans h0.symm, ?_⟩) e fun b hb => ?_⟩
  · rw [(hr.eNNRealIdentity hc.1 S hy'.2.2.2.1 l).1, (hr.eNNRealIdentity hc.1 S hc.2.1 l).1, hy'.2.1]
  choose ζ z1Impl z2Impl using fun i => hs (b i)
  obtain rfl : r ∘ ζ = b := funext z2Impl
  have isOpenMemTarget : ∀ {a b : S.ι → Ω}, (∀ i, b i ∈ O) → (∀ i, O.valuation (a i - b i) < 1) → (∀ i, a i ∈ O) ∧ r ∘ a = r ∘ b :=
    fun {a b} hb hab => by
      have ha : ∀ i, a i ∈ O := fun i => by simpa using add_mem ((O.valuation_le_one_iff _).1 (hab i).le) (hb i)
      exact ⟨ha, funext fun i => (hr.valuationIff_9 (ha i) (hb i)).2 (hab i)⟩
  obtain ⟨y', a1, a2, a3⟩ := S.subringEqValuation l hg O hc.1 ζ z1Impl
    (fun P hP => ((hr.isMaximalIffAlgebraMap hc.1 z1Impl).2.2 P).1 ((hb.1.trans h0).ge (hI hP))) fun i =>
      (hr.valuationIff_9 ((hr.eNNRealIdentity hc.1 S z1Impl l).2 i) ((hr.eNNRealIdentity hc.1 S hc.2.1 l).2 i)).1
        (congrFun ((hr.eNNRealIdentity hc.1 S z1Impl l).1.symm.trans (hb.2.trans (hr.eNNRealIdentity hc.1 S hc.2.1 l).1)) i)
  obtain ⟨a4Impl, ackBound_2⟩ := isOpenMemTarget z1Impl a3
  have isMaximalIffAlgebraMap : ∀ {a : S.ι → Ω}, (∀ i, a i ∈ O) → r ∘ a = r ∘ ζ → OverValuationCondition O a D := fun {a} ha e => by
    have := hr.isMaximalIffAlgebraMap hc.1 ha
    rwa [e, hb.1, h0] at this
  refine Eq.trans (congrArg Set.ncard ?_) (h Ω y' O ((S.subringIffGeneralPosition_2 a1 l).2.1 (by rw [a2]; exact hg)) (isMaximalIffAlgebraMap a4Impl ackBound_2))
  refine Set.ext fun a => ⟨fun ha => ⟨ha.1.1, ha.1.2.1.trans a2.symm, fun i => ?_⟩, fun ha => ?_⟩
  · exact (hr.valuationIff_9 (ha.1.2.2.2.1 i) (a4Impl i)).1 (congrFun (ha.2.trans ackBound_2.symm) i)
  · obtain ⟨b1Impl, b2Impl⟩ := isOpenMemTarget a4Impl ha.2.2
    exact ⟨⟨ha.1, ha.2.1.trans a2, isMaximalIffAlgebraMap b1Impl (b2Impl.trans ackBound_2)⟩, b2Impl.trans ackBound_2⟩
theorem eIdentity_31 {l e e₀ : ℕ} {y : S.ι → Ω} (hy : S.GeneralPositionImpl y) (ht : S.detIdentity_2 y = ⊤) {D} (hD : S.IsPrimeTrdegCondition D) {w : PlaceImpl k Ω}
    (hc : OverValuationCondition (valuationSubringInProof_12 w) y D) (h : S.Loc l D e) {v : PlaceImpl k (S.detIdentity_2 (S.eNNRealIdentity^[l] y))}
    (hl : AlgebraMapIntermediateFieldCondition (S.detIdentity_2 (S.eNNRealIdentity^[l] y)).val w v e₀) : e₀ = e := by
  classical
  obtain ⟨_, _⟩ := S.finiteDimensionalDetIdentity hS hy.ge ht l
  have hvw : (valuationSubringInProof_12 w).comap (algebraMap (S.detIdentity_2 (S.eNNRealIdentity^[l] y)) Ω) = valuationSubringInProof_12 v := by
    ext a
    refine (w.valuationIff_10 (u := (S.detIdentity_2 (S.eNNRealIdentity^[l] y)).val a)).symm.trans (Iff.trans ?_ v.valuationIff_10)
    rw [w.valuationIdentityIff_4, v.valuationIdentityIff_4, map_eq_zero, hl.2]
    exact or_congr_right (mul_nonneg_iff_of_pos_left (by exact_mod_cast hl.1))
  have hcvImpl : OverValuationCondition (valuationSubringInProof_12 v) (aLeCard.transitionMapImpl k (S.eNNRealIdentity^[l] y)) (S.push^[l] D) := by
    rw [← hvw]
    exact (aLeCard.comapIff (S.detIdentity_2 (S.eNNRealIdentity^[l] y)).val (aLeCard.transitionMapImpl k (S.eNNRealIdentity^[l] y)) _).2 (aLeCard.pushInProof_8 S hc l)
  have fderivEqAdd := (aLeCard.resConditionValuationSubring v).top (aLeCard.yIdentity_7 v) hcvImpl (S.placeIffAeval ((aLeCard.evalIffIdealEq _).trans ((S.subringIffGeneralPosition_2 hy.ge l).2.2 hy)) (aLeCard.adjoinEqTop_7 (S.eNNRealIdentity^[l] y))
    (S.pushInProof_23 hD l) hcvImpl).2
  have lw := (S.placeIffAeval hy ht hD hc).2
  have mapDomainEqDegree := (aLeCard.resConditionValuationSubring w).top (aLeCard.yIdentity_7 w) hc lw
  obtain ⟨ψ, hψ⟩ := polynomialIdentityIdentity_15 _ hl
  obtain ⟨O, hO, -⟩ := comapEqMvPolynomial (L := AlgebraicClosure Ω) (valuationSubringInProof_12 w) (Empty.elim : Empty → AlgebraicClosure Ω)
    (algebraicIndependent_empty_type_iff.2 (algebraMap Ω (AlgebraicClosure Ω)).injective)
  let ι₀ := IsScalarTower.toAlgHom k Ω (AlgebraicClosure Ω)
  have hO' : O.comap (ι₀ : Ω →+* AlgebraicClosure Ω) = valuationSubringInProof_12 w := hO
  have hc' : OverValuationCondition O (ι₀ ∘ y) D := (aLeCard.comapIff ι₀ y D).1 (by rw [hO']; exact hc)
  obtain ⟨K, _, _, ρ, r1, r2, addBound, zMod_4⟩ := ValuationHeightToolkit.D.existsPresheafStalk O hc'.1
  have := zMod_4 inferInstance
  obtain ⟨r, hr⟩ : ∃ r : AlgebraicClosure Ω → K, ∀ a (ha : a ∈ O), r a = ρ ⟨a, ha⟩ :=
    ⟨fun a => if h : a ∈ O then ρ ⟨a, h⟩ else 0, fun a ha => dite_eq_left ha⟩
  have hm : ∀ a : valuationSubringInProof_12 w, ((ι₀ : Ω →+* AlgebraicClosure Ω).comp (valuationSubringInProof_12 w).subtype) a ∈ O := fun a => hO'.ge a.2
  obtain ⟨j, hj⟩ : ∃ j : MeasureSubgroupEquivCondition w →ₐ[k] K, j ∘ polynomialIdentity w ∘ y = r ∘ ι₀ ∘ y := by
    let j₀ : MeasureSubgroupEquivCondition w →+* K := Ideal.Quotient.lift (IsLocalRing.maximalIdeal (valuationSubringInProof_12 w)) (ρ.comp (RingHom.codRestrict _ O hm))
      fun a ha => (addBound _).2 ((aLeCard.comapIffValuation_6 (ι₀ : Ω →+* AlgebraicClosure Ω) (a : Ω)).1 (by
        rw [hO']; exact ((valuationSubringInProof_12 w).valuation_lt_one_iff a).1 ha))
    have hMulLeAdd : ∀ a (ha : a ∈ valuationSubringInProof_12 w), j₀ (IsLocalRing.residue (valuationSubringInProof_12 w) ⟨a, ha⟩) = r (ι₀ a) := fun a ha =>
      (hr (ι₀ a) (hm ⟨a, ha⟩)).symm
    refine ⟨⟨j₀, fun c => (hMulLeAdd _ (algebraMapMembership w c)).trans ?_⟩, funext fun i => ?_⟩
    · rw [ι₀.commutes, hr _ (hc'.1 c), r2]
    · have e : polynomialIdentity w (y i) = IsLocalRing.residue (valuationSubringInProof_12 w) ⟨y i, hc.2.1 i⟩ := dite_eq_left (hc.2.1 i)
      exact (congrArg j₀ e).trans (hMulLeAdd _ _)
  obtain ⟨c1, c2⟩ := S.detIdentityIdentity_21 hS ((aLeCard.comapIdentity_7 ι₀ y).trans hy) hD.2.1 hc' h (aLeCard.resCondition hc'.1 ρ r2 addBound hr)
    fun b => by obtain ⟨a, rfl⟩ := r1 b; exact ⟨a, a.2, hr a a.2⟩
  have c3Impl : S.detIdentity_2 (S.eNNRealIdentity^[l] (polynomialIdentity w ∘ y)) = ψ.fieldRange := by
    rw [((aLeCard.resConditionValuationSubring w).eNNRealIdentity hc.1 S hc.2.1 l).1, show polynomialIdentity w ∘ S.eNNRealIdentity^[l] y = ψ ∘ polynomialIdentity v ∘ aLeCard.transitionMapImpl k (S.eNNRealIdentity^[l] y) from
      funext fun i => (hψ (aLeCard.transitionMapImpl k (S.eNNRealIdentity^[l] y) i)).symm, S.detIdentityIdentity_25, AlgHom.fieldRange_eq_map]
    exact congrArg (IntermediateField.map ψ) fderivEqAdd
  rw [← hj, aLeCard.powIdentity_249 S j, S.detIdentityIdentity_25 j, S.detIdentityIdentity_25 j, relfinrank_map_map, c3Impl, show S.detIdentity_2 (polynomialIdentity w ∘ y) = ⊤ from mapDomainEqDegree,
    relfinrank_top_right] at c1 c2
  have ofNatCond := ValuationHeightToolkit.D.comapEqMul O v (by
    rw [IsScalarTower.algebraMap_eq _ Ω (AlgebraicClosure Ω), ← ValuationSubring.comap_comap, hO, hvw]) w e₀ hl ψ hψ
  refine Nat.eq_of_mul_eq_mul_right c1 (ofNatCond.symm.trans (Eq.trans ?_ c2))
  refine Set.ncard_congr (fun σ _ => σ.restrictScalars k ∘ y) (fun σ hσ => ⟨((aLeCard.comapIdentity_7 _ y).trans hy).ge, ?_, ?_⟩)
    (fun σ σ' _ _ e => AlgHom.ext fun a => aLeCard.appIdentity_13 (σ.restrictScalars k) (σ'.restrictScalars k) e a (ht.ge mem_top))
    fun y' hy' => ?_
  · rw [aLeCard.powIdentity_249, aLeCard.powIdentity_249]
    exact funext fun i => (σ.commutes (aLeCard.transitionMapImpl k (S.eNNRealIdentity^[l] y) i)).trans (IsScalarTower.algebraMap_apply _ Ω _ _)
  · have e : O.comap (σ.restrictScalars k : Ω →+* AlgebraicClosure Ω) = valuationSubringInProof_12 w := hσ
    exact (aLeCard.comapIff _ y D).1 (by rw [e]; exact hc)
  · have g0Impl : S.GeneralPositionImpl (ι₀ ∘ y) := (aLeCard.comapIdentity_7 ι₀ y).trans hy
    have g1 : S.GeneralPositionImpl y' := (S.subringIffGeneralPosition_2 hy'.1 l).2.1 (by rw [hy'.2.1]; exact (S.subringIffGeneralPosition_2 g0Impl.ge l).2.2 g0Impl)
    obtain ⟨τ, hτ⟩ := ValuationHeightToolkit.D.subgroupEquiv_2 (k := k) (g0Impl.trans g1.symm)
    obtain ⟨φ, hφ⟩ : ∃ φ : Ω →ₐ[k] AlgebraicClosure Ω, φ ∘ y = y' := ⟨τ.toAlgHom.comp ι₀, hτ⟩
    have g2 : φ ∘ S.eNNRealIdentity^[l] y = ι₀ ∘ S.eNNRealIdentity^[l] y := by rw [← aLeCard.powIdentity_249, ← aLeCard.powIdentity_249, hφ, hy'.2.1]
    refine ⟨⟨(φ : Ω →+* AlgebraicClosure Ω), fun a => (aLeCard.appIdentity_13 φ ι₀ g2 a a.2).trans
      (IsScalarTower.algebraMap_apply _ Ω _ a).symm⟩, ?_, hφ⟩
    have continuousLinearMapInProof := (S.placeIffAeval hy ht hD ((aLeCard.comapIff φ y D).2 (by rw [hφ]; exact hy'.2.2))).2
    exact SetLike.ext fun a => (continuousLinearMapInProof a).trans (lw a).symm
theorem valuationIdentity_109 {l e : ℕ} {y : S.ι → Ω} (hy : S.GeneralPositionImpl y) {O : ValuationSubring Ω} {D} (hD : S.IsPrimeTrdegCondition D) (hc : OverValuationCondition O y D)
    (h : S.Loc l D e) : ∃ u ∈ S.detIdentity_2 y, O.valuation u < 1 ∧ u ≠ 0 ∧
      (∀ a ∈ S.detIdentity_2 y, a ≠ 0 → ∃ n : ℤ, O.valuation a = O.valuation u ^ n) ∧
      (∀ a ∈ S.detIdentity_2 (S.eNNRealIdentity^[l] y), a ≠ 0 → ∃ n : ℤ, O.valuation a = O.valuation u ^ (e * n)) ∧
      ∃ a ∈ S.detIdentity_2 (S.eNNRealIdentity^[l] y), O.valuation a = O.valuation u ^ e := by
  obtain ⟨L, _, _, φ, y, rfl, ht⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (φ : L →ₐ[k] Ω) (y' : S.ι → L),
      y = φ ∘ y' ∧ S.detIdentity_2 y' = ⊤ := ⟨adjoin k (Set.range y), _, _, (adjoin k (Set.range y)).val, aLeCard.transitionMapImpl k y, rfl, aLeCard.adjoinEqTop_7 y⟩
  replace hy : S.GeneralPositionImpl y := (aLeCard.comapIdentity_7 φ y).symm.trans hy
  replace hc := (aLeCard.comapIff φ y D).2 hc
  obtain ⟨w, hw⟩ := (S.placeIffAeval hy ht hD hc).1
  have := (S.finiteDimensionalDetIdentity hS hy.ge ht l).1
  obtain ⟨⟨v, e₀⟩, hl, -⟩ := asIdealIdentity (S.detIdentity_2 (S.eNNRealIdentity^[l] y)).val (by
    rw [finrankLeMinpoly, fieldRange_val]; exact Module.finrank_pos) w
  obtain rfl : e₀ = e := S.eIdentity_31 hS hy ht hD (by rw [hw]; exact hc) h hl
  have le : ∀ a b, w.val a ≤ w.val b → O.valuation (φ a) ≤ O.valuation (φ b) := fun a b hab =>
    (aLeCard.finrankLeDegree (φ : L →+* Ω) a b).1 (by rw [← hw]; exact (w.val.isEquiv_valuation_valuationSubring a b).1 hab)
  have key : ∀ a, a ≠ 0 → O.valuation (φ a) = O.valuation (φ w.valuationIdentity_2) ^ w.valuationIdentity a := fun a ha => by
    have e : w.val a = w.val (w.valuationIdentity_2 ^ w.valuationIdentity a) := by
      rw [w.aevalEqC ha, w.aevalEqC (zpow_ne_zero _ w.valuationIdentityNeZero_2), w.valuationIdentityIdentity, w.valuationIdentityEqOne, mul_one]
    rw [← map_zpow₀, ← map_zpow₀]
    exact le_antisymm (le _ _ e.le) (le _ _ e.ge)
  rw [aLeCard.powIdentity_249, S.detIdentityIdentity_25, S.detIdentityIdentity_25, ht]
  refine ⟨φ w.valuationIdentity_2, ⟨_, mem_top, rfl⟩, (aLeCard.comapIffValuation_6 (φ : L →+* Ω) _).1 (by
    rw [← hw]; exact (aLeCard.valuationSubringIff_5 w).2 (w.algebraMapIff_3.1 w.valuationIdentityEqExp.le)), (map_ne_zero φ).2 w.valuationIdentityNeZero_2, ?_, ?_,
    φ v.valuationIdentity_2, ⟨_, v.valuationIdentity_2.2, rfl⟩, ?_⟩
  · rintro _ ⟨a, -, rfl⟩ ha
    exact ⟨_, key a ((map_ne_zero φ).1 ha)⟩
  · rintro _ ⟨a, ha', rfl⟩ ha
    exact ⟨v.valuationIdentity ⟨a, ha'⟩, (key a ((map_ne_zero φ).1 ha)).trans (congrArg _ (hl.2 ⟨a, ha'⟩))⟩
  · have e1 : w.valuationIdentity v.valuationIdentity_2 = e₀ * v.valuationIdentity v.valuationIdentity_2 := hl.2 v.valuationIdentity_2
    rw [key _ fun e => v.valuationIdentityNeZero_2 (Subtype.ext e), e1, v.valuationIdentityEqOne, mul_one, zpow_natCast]

theorem hcritAppIdentity : {D | S.IsPrimeTrdegCondition D ∧ S.LocGeneralPositionCondition D}.Finite := by
  obtain ⟨Δ, hΔ, -, hcrit, -⟩ := S.existsIsAlgClosedSubring hS
  obtain ⟨Ω', _, _, y, hy, -⟩ := S.appIdentity_2
  have hpushImpl : S.push S.I = S.I := by
    have h1 := S.pushIdentity_2 y
    have h2 : S.GeneralPositionImpl (S.eNNRealIdentity y) := (S.generalPositionIff hy.ge).2 hy
    rw [hy] at h1
    rw [← h1]
    exact h2
  have hg : bind₁ S.F Δ ∉ S.I := by
    intro h
    have h' : Δ ∈ S.push S.I := Ideal.mem_comap.2 h
    rw [hpushImpl] at h'
    exact hΔ h'
  refine (S.appIdentityIntermediateFieldMem hg).subset ?_
  rintro D ⟨hD, hc⟩
  exact ⟨hD, Ideal.mem_comap.1 (hcrit D hD.1 hD.2.1 hc)⟩
omit hS in
theorem pushInProof_14 {D : Ideal S.R} (h : S.IsPrimeTrdegCondition D) (j : ℕ) : S.IsPrimeTrdegCondition (S.push^[j] D) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (S.pushIff_2 ih.1 ih.2.1).2 ih

omit hS in
theorem pushEqD {D : Ideal S.R} (h : S.IsPrimeTrdegCondition D) : ∃ D', S.IsPrimeTrdegCondition D' ∧ S.push D' = D := by
  obtain ⟨K, _, _, _, z, hz⟩ := ValuationHeightToolkit.D.valuationIdentity_4 (k := k) h.1
  have hSubringEqUnfold : S.subringInProof_3 z := by unfold subringInProof_3; rw [hz]; exact h.2.1
  obtain ⟨y, hy, rfl⟩ := S.gEqInl hSubringEqUnfold
  have hp : (colLeSpan k y).IsPrime := by unfold colLeSpan; exact RingHom.ker_isPrime _
  refine ⟨colLeSpan k y, ?_, ?_⟩
  · exact (S.pushIff_2 hp hy).1 (by rw [← S.pushIdentity_2 y, hz]; exact h)
  · rw [← S.pushIdentity_2 y, hz]

omit hS in
theorem pushIff {D : Ideal S.R} (h : S.IsPrimeTrdegCondition D) :
    S.PushLamCondition D ↔ ∃ π, 0 < π ∧ ∀ D', S.IsPrimeTrdegCondition D' → (S.push^[π] D' = D ↔ D' = D) := by
  constructor
  · intro hE
    set B : Set (Ideal S.R) := {D' | S.IsPrimeTrdegCondition D' ∧ ∃ j, S.push^[j] D' = D} with hB
    have hfin : B.Finite := hE
    have : Finite B := hfin.to_subtype
    have hpre : ∀ x : B, ∃ y : B, S.push y.1 = x.1 := by
      rintro ⟨x, hx, j, hj⟩
      obtain ⟨y, hy, hyx⟩ := S.pushEqD hx
      exact ⟨⟨y, hy, j + 1, by rw [Function.iterate_succ_apply, hyx, hj]⟩, hyx⟩
    choose g hg using hpre
    have ginj : Function.Injective g := fun a b hab => Subtype.ext (by rw [← hg a, ← hg b, hab])
    have hInjectiveIffSurjectiveIdentity_2 := Finite.injective_iff_surjective.1 ginj
    have hclosed : ∀ x : B, S.push x.1 ∈ B := by
      intro x
      obtain ⟨y, rfl⟩ := hInjectiveIffSurjectiveIdentity_2 x
      rw [hg]
      exact y.2
    obtain ⟨f, hf⟩ : ∃ f : B → B, ∀ x, (f x).1 = S.push x.1 :=
      ⟨fun x => ⟨_, hclosed x⟩, fun _ => rfl⟩
    have finj : Function.Injective f := by
      intro a b hab
      obtain ⟨a', rfl⟩ := hInjectiveIffSurjectiveIdentity_2 a
      obtain ⟨b', rfl⟩ := hInjectiveIffSurjectiveIdentity_2 b
      have h1 := congrArg Subtype.val hab
      rw [hf, hf, hg, hg] at h1
      rw [Subtype.ext h1]
    have hInjectiveIffSurjectiveIdentity := Finite.injective_iff_surjective.1 finj
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm B, ⇑σ = f := ⟨Equiv.ofBijective f ⟨finj, hInjectiveIffSurjectiveIdentity⟩, rfl⟩
    have hvalImpl : ∀ n (x : B), ((f^[n]) x).1 = S.push^[n] x.1 := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, ih]
    have key : ∀ x : B, S.push^[orderOf σ] x.1 = x.1 := by
      intro x
      rw [← hvalImpl, ← hσ, Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
      rfl
    refine ⟨orderOf σ, orderOf_pos σ, fun D' hD' => ⟨fun h' => ?_, fun h' => ?_⟩⟩
    · have h2 : S.push^[orderOf σ] D' = D' := key ⟨D', hD', _, h'⟩
      exact h2.symm.trans h'
    · rw [h']
      exact key ⟨D, h, 0, rfl⟩
  · rintro ⟨π, hπ, hD⟩
    have hper : Function.IsPeriodicPt S.push π D := (hD D h).2 rfl
    have h1 : ∀ q D', S.IsPrimeTrdegCondition D' → S.push^[q * π] D' = D → D' = D := by
      intro q
      induction q with
      | zero => intro D' _ h'; simpa using h'
      | succ q ih =>
        intro D' hD' h'
        have h3 : S.push^[q * π] (S.push^[π] D') = D := by
          rw [← Function.iterate_add_apply]
          rw [show (q + 1) * π = q * π + π by ring] at h'
          exact h'
        exact (hD D' hD').1 (ih _ (S.pushInProof_14 hD' π) h3)
    have h2 : ∀ r D', S.IsPrimeTrdegCondition D' → ∃ D'', S.IsPrimeTrdegCondition D'' ∧ S.push^[r] D'' = D' := by
      intro r
      induction r with
      | zero => intro D' hD'; exact ⟨D', hD', rfl⟩
      | succ r ih =>
        intro D' hD'
        obtain ⟨E, hE, hEImpl⟩ := ih D' hD'
        obtain ⟨F, hF, rfl⟩ := S.pushEqD hE
        exact ⟨F, hF, by rw [Function.iterate_succ_apply]; exact hEImpl⟩
    apply Set.Finite.subset (Set.finite_range (fun r : Fin π => S.push^[r] D))
    rintro D' ⟨hD', j, hj⟩
    obtain ⟨E, hE, hEImpl⟩ := h2 (j * π - j) D' hD'
    have hjle : j ≤ j * π := Nat.le_mul_of_pos_right _ hπ
    have h4 : S.push^[j * π] E = D := by
      rw [show j * π = j + (j * π - j) by omega, Function.iterate_add_apply, hEImpl, hj]
    have hWittVectorGt : E = D := h1 j E hE h4
    refine ⟨⟨(j * π - j) % π, Nat.mod_lt _ hπ⟩, ?_⟩
    show S.push^[(j * π - j) % π] D = D'
    rw [hper.iterate_mod_apply, ← hWittVectorGt, hEImpl]
omit [IsAlgClosed k] hS in
theorem intermediateFieldIdentity_34 (s : Set Ω) : algebraicIndependentEqZero (⊥ : IntermediateField k Ω) s = algebraicIndependentEqZero k s := by
  unfold algebraicIndependentEqZero
  have h0 : Algebra.trdeg k (⊥ : IntermediateField k Ω) = 0 := by
    rw [trdeg_eq_zero_iff]; infer_instance
  have : FaithfulSMul (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have h1 := trdeg_add_eq k (⊥ : IntermediateField k Ω) (A := adjoin (⊥ : IntermediateField k Ω) s)
  rw [h0, zero_add] at h1
  rw [h1]
  have h2 : (adjoin (⊥ : IntermediateField k Ω) s).restrictScalars k = adjoin k s := by
    rw [restrictScalars_adjoin]
    refine le_antisymm (adjoin_le_iff.mpr (Set.union_subset ?_ (subset_adjoin k s)))
      (adjoin.mono _ _ _ Set.subset_union_right)
    intro x hx
    exact (bot_le : (⊥ : IntermediateField k Ω) ≤ adjoin k s) hx
  rw [← h2]
  rfl



omit hS in
theorem powEqPush_2 (l : ℕ) (y : S.ι → Ω) :
    colLeSpan k (S.eNNRealIdentity^[l] y) = S.push^[l] (colLeSpan k y) := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, ih, S.pushIdentity_2, Function.iterate_succ_apply]

omit hS [IsAlgClosed k] in
theorem powIdentity_878 {Ω' : Type} [Field Ω'] [Algebra k Ω'] (τ : Ω →ₐ[k] Ω') (l : ℕ)
    (y : S.ι → Ω) : S.eNNRealIdentity^[l] (τ ∘ y) = τ ∘ S.eNNRealIdentity^[l] y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext i
    show aeval (τ ∘ y) (S.F i) = τ (aeval y (S.F i))
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl

omit hS [IsAlgClosed k] in
theorem ringHomMemKerEq_5 {ι Ω' : Type} [Field Ω'] [Algebra k Ω'] (τ : Ω →ₐ[k] Ω')
    (y : ι → Ω) : colLeSpan k (τ ∘ y) = colLeSpan k y := by
  ext P
  simp only [colLeSpan, RingHom.mem_ker]
  rw [show aeval (⇑τ ∘ y) P = τ (aeval y P) by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl]
  exact map_eq_zero_iff τ τ.toRingHom.injective

omit hS in
theorem powIdentity_1031 [IsAlgClosed Ω] {D : Ideal S.R} {π : ℕ} (hπ : S.push^[π] D = D)
    {z : S.ι → Ω} (hz : colLeSpan k z = D) : ∃ y, colLeSpan k y = D ∧ S.eNNRealIdentity^[π] y = z := by
  obtain ⟨τ, hτ⟩ := ValuationHeightToolkit.D.subgroupEquiv_2 (y := S.eNNRealIdentity^[π] z) (y' := z)
    (by rw [S.powEqPush_2, hz, hπ])
  refine ⟨(τ : Ω →ₐ[k] Ω) ∘ z, ?_, ?_⟩
  · rw [ringHomMemKerEq_5, hz]
  · rw [S.powIdentity_878]
    exact hτ

theorem ncardEqPow_2 [IsAlgClosed Ω] {D : Ideal S.R} (h : S.IsPrimeTrdegCondition D) {π : ℕ}
    (hπ : S.push^[π] D = D) {z : S.ι → Ω} (hz : colLeSpan k z = D) :
    {y | colLeSpan k y = D ∧ S.eNNRealIdentity^[π] y = z}.ncard * S.d ^ π = S.d ^ (π * S.n) := by
  obtain ⟨y0Impl, hPowIdentity_987, hPowIdentity_988⟩ := S.powIdentity_1031 hπ hz
  have hdiscInProof_2 : S.subringInProof_3 y0Impl := by
    show S.I ≤ colLeSpan k y0Impl
    rw [hPowIdentity_987]; exact h.2.1
  have hc := S.ncardEqFinrank hS hdiscInProof_2 π
  rw [hPowIdentity_987, hPowIdentity_988] at hc
  rw [hc]
  have hlt : Algebra.trdeg k (S.R ⧸ D) < Cardinal.aleph0 :=
    lt_of_le_of_lt le_self_add (by rw [h.2.2]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hlt
  have hmn : m + 1 = S.n := by
    have := h.2.2
    rw [hm] at this
    exact_mod_cast this
  have htrImpl : algebraicIndependentEqZero (⊥ : IntermediateField k Ω) (Set.range y0Impl) = (m : Cardinal) := by
    rw [intermediateFieldIdentity_34, ValuationHeightToolkit.D.trdegIdentity, hPowIdentity_987, hm]
  have hitImpl := S.detIdentityEqPow_4 ⊥ hdiscInProof_2 htrImpl π
  rw [hPowIdentity_988, bot_sup_eq, bot_sup_eq] at hitImpl
  have torsionPoints : S.ringHomEqSupport ⊥ z = S.ringHomEqSupport ⊥ y0Impl := S.botIdentity_7 (hz.trans hPowIdentity_987.symm)
  rw [torsionPoints] at hitImpl
  have hr := Nat.eq_of_mul_eq_mul_right (S.valuePos_188 ⊥ hdiscInProof_2) hitImpl
  rw [hr, ← pow_add, ← hmn]
  ring_nf


omit hS [IsAlgClosed k] in
theorem aevalMemDetIdentity (x : S.ι → Ω) (P : S.R) : aeval x P ∈ S.detIdentity_2 x := by
  apply IntermediateField.algebra_adjoin_le_adjoin k (Set.range x)
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨P, rfl⟩

omit hS [IsAlgClosed k] in
theorem detIdentityBound_10 (l : ℕ) (y : S.ι → Ω) : S.detIdentity_2 (S.eNNRealIdentity^[l] y) ≤ S.detIdentity_2 y := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    refine le_trans ?_ ih
    rw [detIdentity_2, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact aevalMemDetIdentity S _ _

omit hS in
theorem subringInProof_472 {y : S.ι → Ω} (hy : S.subringInProof_3 y) (l : ℕ) : S.subringInProof_3 (S.eNNRealIdentity^[l] y) := by
  induction l with
  | zero => exact hy
  | succ l ih => rw [Function.iterate_succ_apply']; exact ih.eNNRealIdentity

omit hS in
theorem generalPosition_18 {y : S.ι → Ω} (hy : S.GeneralPositionImpl y) (l : ℕ) : S.GeneralPositionImpl (S.eNNRealIdentity^[l] y) := by
  induction l with
  | zero => exact hy
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.generalPositionIff (subringInProof_472 S (le_of_eq hy.symm) l)).2 ih

omit hS in
theorem trdegIdentity_30 : Algebra.trdeg k (S.R ⧸ S.I) = S.n := by
  obtain ⟨Ω', _, _, y, hy, -⟩ := S.appIdentity_2
  rw [← hy, ← ValuationHeightToolkit.D.trdegIdentity]
  exact (S.gEqZero (le_of_eq hy.symm)).1 hy

omit hS in
theorem unfoldRingHom {y : S.ι → Ω} (hy : S.subringInProof_3 y) {D : Ideal S.R} (h : S.IsPrimeTrdegCondition D) {l : ℕ}
    (hl : colLeSpan k (S.eNNRealIdentity^[l] y) = D) : S.IsPrimeTrdegCondition (colLeSpan k y) := by
  refine ⟨by unfold colLeSpan; exact RingHom.ker_isPrime _, hy, ?_⟩
  have hD := h.2.2
  rw [← hl, ← ValuationHeightToolkit.D.trdegIdentity] at hD
  rw [← ValuationHeightToolkit.D.trdegIdentity]
  have h1 : algebraicIndependentEqZero k (Set.range (S.eNNRealIdentity^[l] y)) ≤ algebraicIndependentEqZero k (Set.range y) :=
    trdeg_le_of_injective (IntermediateField.inclusion (detIdentityBound_10 S l y))
      (IntermediateField.inclusion_injective _)
  have h2 : algebraicIndependentEqZero k (Set.range y) ≤ S.n := by
    rw [ValuationHeightToolkit.D.trdegIdentity, ← trdegIdentity_30 S]
    refine trdeg_le_of_surjective (Ideal.Quotient.factorₐ k hy) ?_
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ p, rfl⟩
  have h3 : algebraicIndependentEqZero k (Set.range y) ≠ S.n := by
    intro he
    have hg := generalPosition_18 S ((S.gEqZero hy).2 he) l
    rw [ValuationHeightToolkit.D.trdegIdentity, hg, trdegIdentity_30 S] at hD
    norm_cast at hD
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, algebraicIndependentEqZero k (Set.range y) = m :=
    Cardinal.lt_aleph0.1 (lt_of_le_of_lt h2 (Cardinal.natCast_lt_aleph0))
  obtain ⟨j, hj⟩ : ∃ j : ℕ, algebraicIndependentEqZero k (Set.range (S.eNNRealIdentity^[l] y)) = j :=
    Cardinal.lt_aleph0.1 (lt_of_le_of_lt (h1.trans h2) (Cardinal.natCast_lt_aleph0))
  rw [hm] at h1 h2 h3 ⊢
  rw [hj] at h1 hD
  norm_cast at h1 h2 h3 hD ⊢
  omega

theorem existsSMembershipToFinset [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.subringInProof_3 z) :
    ∃ f : (S.ι → Ω) → ℕ, ∑ y ∈ (S.sMembership l z).toFinset, f y = S.d ^ (l * S.n) ∧
      ∀ y, S.subringInProof_3 y → 0 < f y ∧ ∀ e', S.Loc l (colLeSpan k y) e' → e' = f y := by
  classical
  have hp : ∀ y : S.ι → Ω, (colLeSpan k y).IsPrime := fun y => RingHom.ker_isPrime _
  let f : (S.ι → Ω) → ℕ := fun y =>
    if hy : S.subringInProof_3 y then (S.algebraMapMemPolynomial hS l (hp y) hy).choose else 0
  have hf : ∀ y (hy : S.subringInProof_3 y), f y = (S.algebraMapMemPolynomial hS l (hp y) hy).choose := fun y hy => dif_pos hy
  obtain ⟨χ, hm, hd, hχ⟩ := S.aevalEqSMembership hS l 0
  have hc := hχ Ω z f hz fun y hy _ => by
    rw [hf y hy]; exact (S.algebraMapMemPolynomial hS l (hp y) hy).choose_spec.2.2.1
  refine ⟨f, ?_, fun y hy => ?_⟩
  · have h2 := congrArg Polynomial.natDegree hc
    rw [hm.natDegree_map, hd, Polynomial.natDegree_prod_of_monic] at h2
    · rw [h2]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [(Polynomial.monic_X_sub_C _).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    · intro y _
      exact (Polynomial.monic_X_sub_C _).pow _
  · rw [hf y hy]
    exact ⟨(S.algebraMapMemPolynomial hS l (hp y) hy).choose_spec.1,
      (S.algebraMapMemPolynomial hS l (hp y) hy).choose_spec.2.2.2⟩

theorem existsSubring_27 [IsAlgClosed Ω] {D : Ideal S.R} (h : S.IsPrimeTrdegCondition D) {π e : ℕ}
    (hπ : S.push^[π] D = D) (he : S.Loc π D e) {z : S.ι → Ω} (hz : colLeSpan k z = D) :
    ∃ c r : ℕ, 0 < c ∧ c * S.d ^ π = S.d ^ (π * S.n) ∧ e * c + r = S.d ^ (π * S.n) ∧
      (r = 0 ↔ ∀ y, S.subringInProof_3 y → S.eNNRealIdentity^[π] y = z → colLeSpan k y = D) := by
  classical
  have hdiscInProof_2 : S.subringInProof_3 z := show S.I ≤ colLeSpan k z by rw [hz]; exact h.2.1
  obtain ⟨f, hsum, hf⟩ := S.existsSMembershipToFinset hS π hdiscInProof_2
  have hcard := S.ncardEqPow_2 hS h hπ hz
  set T := (S.sMembership π z).toFinset
  have hT : ∀ y, y ∈ T ↔ S.subringInProof_3 y ∧ S.eNNRealIdentity^[π] y = z := fun y => Set.Finite.mem_toFinset _
  have hfil : ((T.filter fun y => colLeSpan k y = D : Finset _) : Set (S.ι → Ω)) =
      {y | colLeSpan k y = D ∧ S.eNNRealIdentity^[π] y = z} := by
    ext y
    simp only [Finset.coe_filter, hT, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩; exact ⟨⟨show S.I ≤ colLeSpan k y by rw [h3]; exact h.2.1, h2⟩, h3⟩
  have hpos : 0 < S.d ^ (π * S.n) := pow_pos (by have := S.two_le; omega) _
  refine ⟨(T.filter fun y => colLeSpan k y = D).card, ∑ y ∈ T.filter (fun y => ¬ colLeSpan k y = D), f y,
    ?_, ?_, ?_, ?_⟩
  · rw [← Set.ncard_coe_finset, hfil]
    rcases Nat.eq_zero_or_pos {y | colLeSpan k y = D ∧ S.eNNRealIdentity^[π] y = z}.ncard with h0 | h0
    · rw [h0, zero_mul] at hcard; omega
    · exact h0
  · rw [← Set.ncard_coe_finset, hfil, hcard]
  · rw [← hsum, ← Finset.sum_filter_add_sum_filter_not T (fun y => colLeSpan k y = D)]
    congr 1
    rw [Finset.card_eq_sum_ones, Finset.mul_sum, mul_one]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_filter, hT] at hy
    exact (hf y hy.1.1).2 e (hy.2 ▸ he)
  · rw [Finset.sum_eq_zero_iff]
    constructor
    · intro h0 y hy hyz
      by_contra hNeInProof
      have := h0 y (by rw [Finset.mem_filter, hT]; exact ⟨⟨hy, hyz⟩, hNeInProof⟩)
      have := (hf y hy).1
      omega
    · intro hallImpl y hy
      rw [Finset.mem_filter, hT] at hy
      exact absurd (hallImpl y hy.1.1 hy.1.2) hy.2

theorem iffPush {D : Ideal S.R} (h : S.IsPrimeTrdegCondition D) {π e : ℕ} (hπ : S.push^[π] D = D) (he : S.Loc π D e) :
    e ≤ S.d ^ π ∧ (e = S.d ^ π ↔ ∀ D', S.IsPrimeTrdegCondition D' → S.push^[π] D' = D → D' = D) := by
  obtain ⟨K, _, _, _, z, hz⟩ := ValuationHeightToolkit.D.valuationIdentity_4 (k := k) h.1
  obtain ⟨c, r, hc, hcd, hs, hr⟩ := S.existsSubring_27 hS h hπ he hz
  refine ⟨?_, ⟨fun hed D' hD' hpushImpl => ?_, fun hallImpl => ?_⟩⟩
  · refine Nat.le_of_mul_le_mul_right ?_ hc
    rw [mul_comm (S.d ^ π), hcd, ← hs]
    exact Nat.le_add_right _ _
  · by_contra hNeInProof
    obtain ⟨K', _, _, _, w, hw⟩ := ValuationHeightToolkit.D.valuationIdentity_4 (k := k) hD'.1
    have hz' : colLeSpan k (S.eNNRealIdentity^[π] w) = D := by rw [S.powEqPush_2, hw, hpushImpl]
    obtain ⟨c', r', hc', hDerivativeIdentity_8, hs', hr'⟩ := S.existsSubring_27 hS h hπ he hz'
    have hr0 : r' ≠ 0 := fun h0 => hNeInProof (hw ▸ hr'.1 h0 w
      (show S.I ≤ colLeSpan k w by rw [hw]; exact hD'.2.1) rfl)
    rw [hed] at hs'
    rw [mul_comm] at hDerivativeIdentity_8
    omega
  · have : r = 0 := hr.2 fun y hy hyz => by
      have hl : colLeSpan k (S.eNNRealIdentity^[π] y) = D := by rw [hyz, hz]
      exact hallImpl _ (S.unfoldRingHom hy h hl) (by rw [← S.powEqPush_2, hl])
    rw [this, add_zero, ← hcd] at hs
    exact Nat.eq_of_mul_eq_mul_right hc (hs.trans (mul_comm _ _))
theorem locInProof_55 {D : Ideal S.R} (l : ℕ) (hc : ∀ j ≤ l, ¬ S.LocGeneralPositionCondition (S.push^[j] D)) :
    S.Loc (l + 1) D 1 := by
  induction l with
  | zero => simpa [LocGeneralPositionCondition] using hc 0 le_rfl
  | succ l ih =>
    have h1 := ih (fun j hj => hc j (by omega))
    have h2 : S.Loc 1 (S.push^[l + 1] D) 1 := by
      have := hc (l + 1) le_rfl
      simpa [LocGeneralPositionCondition] using this
    simpa using S.locInProof_29 hS h1 h2

omit hS in
theorem pushInProof_13 {D : Ideal S.R} (hD : S.IsPrimeTrdegCondition D) (j : ℕ) : S.IsPrimeTrdegCondition (S.push^[j] D) := by
  induction j with
  | zero => simpa using hD
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2, -⟩ := id ih
    exact (S.pushIff_2 h1 h2).2 ih

theorem pushIdentity_30 {D : Ideal S.R} (hD : S.IsPrimeTrdegCondition D) (hE : S.PushLamCondition D) :
    ∃ π, 0 < π ∧ S.push^[π] D = D ∧ ∃ j < π, S.LocGeneralPositionCondition (S.push^[j] D) := by
  obtain ⟨π, hπ, h⟩ := (S.pushIff hD).1 hE
  have hper : S.push^[π] D = D := (h D hD).2 rfl
  refine ⟨π, hπ, hper, ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨hP, hI, -⟩ := id hD
  obtain ⟨e, -, -, hl, hu⟩ := S.algebraMapMemPolynomial hS π hP hI
  have hfull := (S.iffPush hS hD hper hl).2.2 (fun D' hD' h' => (h D' hD').1 h')
  have h1 : S.Loc π D 1 := by
    obtain ⟨l, rfl⟩ : ∃ l, π = l + 1 := ⟨π - 1, by omega⟩
    exact S.locInProof_55 hS l (fun j hj => hno j (by omega))
  have he := hu 1 h1
  subst he
  have hd : 1 < S.d ^ π := Nat.one_lt_pow (by omega) (by have := S.two_le; omega)
  rw [← hfull] at hd
  exact lt_irrefl 1 hd

theorem biUnionFiniteIio : {D | S.IsPrimeTrdegCondition D ∧ S.PushLamCondition D}.Finite := by
  refine ((S.hcritAppIdentity hS).biUnion fun c _ =>
    (Set.finite_Iio (Function.minimalPeriod S.push c)).image fun i => S.push^[i] c).subset ?_
  rintro D ⟨hD, hE⟩
  obtain ⟨π, hπ, hper, j, hj, hc⟩ := S.pushIdentity_30 hS hD hE
  have hcp : Function.IsPeriodicPt S.push π (S.push^[j] D) := by
    show S.push^[π] (S.push^[j] D) = S.push^[j] D
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  have hmp := hcp.minimalPeriod_pos hπ
  refine Set.mem_biUnion (x := S.push^[j] D) ⟨S.pushInProof_13 hD j, hc⟩
    ⟨(π - j) % Function.minimalPeriod S.push (S.push^[j] D), Nat.mod_lt _ hmp, ?_⟩
  show S.push^[(π - j) % Function.minimalPeriod S.push (S.push^[j] D)] (S.push^[j] D) = D
  rw [Function.iterate_mod_minimalPeriod_eq, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hj.le, hper]
theorem pushIff_9 {D : Ideal S.R} (h : S.IsPrimeTrdegCondition D) : S.PushLamCondition (S.push D) ↔ S.PushLamCondition D := by
  constructor
  · intro hE
    refine hE.subset ?_
    rintro D' ⟨hD', j, hj⟩
    exact ⟨hD', j + 1, by rw [Function.iterate_succ_apply', hj]⟩
  · intro hE
    obtain ⟨π, hπ, H⟩ := (S.pushIff h).1 hE
    have hper : S.push^[π] D = D := (H D h).2 rfl
    refine hE.subset ?_
    rintro D' ⟨hD', j, hj⟩
    refine ⟨hD', (π - 1) + j, ?_⟩
    have hπ' : π - 1 + 1 = π := Nat.sub_add_cancel hπ
    rw [Function.iterate_add_apply, hj, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, hπ', hper]
omit hS in
theorem pushInProof_16 {D : Ideal S.R} (h : S.IsPrimeTrdegCondition D) (j : ℕ) : S.IsPrimeTrdegCondition (S.push^[j] D) := by
  induction j with
  | zero => simpa only [Function.iterate_zero, id] using h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (S.pushIff_2 ih.1 ih.2.1).2 ih
theorem notPushIffPush {D : Ideal S.R} (h : S.IsPrimeTrdegCondition D) (hf : S.LeadInlCarrier (S.push '' {c | S.IsPrimeTrdegCondition c ∧ S.LocGeneralPositionCondition c}) D) :
    ¬ S.PushLamCondition D := by
  intro hE
  obtain ⟨π, hπ, hu⟩ := (S.pushIff h).1 hE
  have hfix : S.push^[π] D = D := (hu D h).2 rfl
  have hnc : ∀ j, j < π → S.Loc 1 (S.push^[j] D) 1 := by
    intro j hj
    by_contra hc
    apply hf (π - j - 1) (S.push (S.push^[j] D)) ⟨_, ⟨S.pushInProof_16 h j, hc⟩, rfl⟩
    rw [← Function.iterate_succ_apply' S.push j D, ← Function.iterate_add_apply]
    rw [show π - j - 1 + (j + 1) = π by omega, hfix]
  have hloc : ∀ m, 1 ≤ m → m ≤ π → S.Loc m D 1 := by
    intro m h1 hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · have h0 := hnc 0 (by omega)
        simpa only [Function.iterate_zero, id] using h0
      · have h2 := S.locInProof_29 hS (ih hm0 (by omega)) (hnc m (by omega))
        rwa [one_mul] at h2
  have h1 : 1 = S.d ^ π :=
    (S.iffPush hS h hfix (hloc π hπ le_rfl)).2.2 (fun D' hD' hp => (hu D' hD').1 hp)
  have h2 : 1 < S.d ^ π := Nat.one_lt_pow (by omega) (by have := S.two_le; omega)
  omega
omit hS in
theorem isPrimeEqP {A B : Type*} [CommRing A] [CommRing B] [IsDomain A]
    [IsIntegrallyClosed A] [IsDomain B] (f : A →+* B) (hf : Function.Injective f)
    (hi : f.IsIntegral) {p : Ideal A} [p.IsPrime]
    (Q : Ideal B) [Q.IsPrime] (hle : p ≤ Q.comap f) : ∃ P ≤ Q, P.IsPrime ∧ P.comap f = p := by
  let _ := f.toAlgebra
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hf
  have : Algebra.IsIntegral A B := ⟨hi⟩
  obtain ⟨P, hPQ, hP, hlo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p) (q := Q.under A) Q hle
  exact ⟨P, hPQ, hP, hlo.over.symm⟩

omit hS in
theorem pushIdentity_22 : S.push S.I = S.I := by
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.appIdentity_2
  have hdiscInProof_2 : S.subringInProof_3 y := hy.ge
  have h := (S.generalPositionIff hdiscInProof_2).mpr hy
  unfold GeneralPositionImpl at h
  rwa [S.pushIdentity_2, hy] at h

omit hS in
theorem injectiveInProof_255 (φ : S.R ⧸ S.I →ₐ[k] S.R ⧸ S.I)
    (hφ : ∀ a, φ (Ideal.Quotient.mk S.I a) = Ideal.Quotient.mk S.I (bind₁ S.F a)) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [hφ, Ideal.Quotient.eq_zero_iff_mem] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have h : a ∈ S.push S.I := hx
  rwa [S.pushIdentity_22] at h

omit hS in
theorem toRingHomIsIntegral (φ : S.R ⧸ S.I →ₐ[k] S.R ⧸ S.I)
    (hφ : ∀ a, φ (Ideal.Quotient.mk S.I a) = Ideal.Quotient.mk S.I (bind₁ S.F a)) :
    φ.toRingHom.IsIntegral := by
  have := S.prime
  let ι : (S.R ⧸ S.I) →ₐ[k] FractionRing (S.R ⧸ S.I) :=
    IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
  have hι : Function.Injective ι := IsFractionRing.injective (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
  let y : S.ι → FractionRing (S.R ⧸ S.I) := fun i => ι (Ideal.Quotient.mk S.I (X i))
  have hy : ∀ P : S.R, aeval y P = ι (Ideal.Quotient.mk S.I P) := by
    intro P
    have h : aeval y = ι.comp (Ideal.Quotient.mkₐ k S.I) :=
      MvPolynomial.algHom_ext (fun i => by simp [y])
    rw [h]
    rfl
  have hdiscInProof_2 : S.subringInProof_3 y := fun P hP => by
    show P ∈ RingHom.ker (aeval y : S.R →ₐ[k] FractionRing (S.R ⧸ S.I))
    rw [RingHom.mem_ker, hy, Ideal.Quotient.eq_zero_iff_mem.mpr hP, map_zero]
  have hX : ∀ i, φ.toRingHom.IsIntegralElem (Ideal.Quotient.mk S.I (X i)) := by
    intro i
    obtain ⟨p, hpmImpl, hp⟩ := S.isIntegralAdjoin_6 hdiscInProof_2 i
    let g : (S.R ⧸ S.I) →ₐ[k] FractionRing (S.R ⧸ S.I) := ι.comp φ
    have hT : Algebra.adjoin k (Set.range (S.eNNRealIdentity y)) ≤ g.range := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨Ideal.Quotient.mk S.I (X j), ?_⟩
      show ι (φ _) = aeval y (S.F j)
      rw [hφ, bind₁_X_right, hy]
    have hlift :
        p.map (algebraMap (Algebra.adjoin k (Set.range (S.eNNRealIdentity y))) (FractionRing (S.R ⧸ S.I)))
        ∈ Polynomial.lifts g.toRingHom := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      obtain ⟨b, hb⟩ := hT (p.coeff n).2
      exact ⟨b, hb⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (hpmImpl.map _)
    refine ⟨q, hqm, hι ?_⟩
    rw [map_zero]
    show ι.toRingHom (Polynomial.eval₂ φ.toRingHom (Ideal.Quotient.mk S.I (X i)) q) = 0
    rw [Polynomial.hom_eval₂]
    show Polynomial.eval₂ g.toRingHom (y i) q = 0
    rw [← Polynomial.eval_map, hq, Polynomial.eval_map]
    exact hp
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction a using MvPolynomial.induction_on with
  | C c =>
    have h : Ideal.Quotient.mk S.I (C c) = φ.toRingHom (Ideal.Quotient.mk S.I (C c)) := by
      show _ = φ _
      rw [hφ, bind₁_C_right]
    rw [h]
    exact φ.toRingHom.isIntegralElem_map
  | add p q hp hq =>
    rw [map_add]
    exact RingHom.IsIntegralElem.add _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact RingHom.IsIntegralElem.mul _ hp (hX i)

theorem pBound_10 {P : Ideal S.R} (hP : P.IsPrime) (hI : S.I ≤ P) {D} (h : S.IsPrimeTrdegCondition D) (he : S.PushLamCondition D) (hle : D ≤ S.push P) :
    ∃ D', S.IsPrimeTrdegCondition D' ∧ S.PushLamCondition D' ∧ D' ≤ P := by
  have := S.prime
  have := S.normal
  have := hP
  let φ : (S.R ⧸ S.I) →ₐ[k] (S.R ⧸ S.I) :=
    Ideal.Quotient.liftₐ S.I ((Ideal.Quotient.mkₐ k S.I).comp (bind₁ S.F))
      (fun a ha => by
        show Ideal.Quotient.mk S.I (bind₁ S.F a) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (S.maps a ha))
  have hφ : ∀ a, φ (Ideal.Quotient.mk S.I a) = Ideal.Quotient.mk S.I (bind₁ S.F a) := fun a => rfl
  have hinj := S.injectiveInProof_255 φ hφ
  have hint := S.toRingHomIsIntegral φ hφ
  have : (P.map (Ideal.Quotient.mk S.I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have : (D.map (Ideal.Quotient.mk S.I)).IsPrime := by
    have := h.1
    exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact h.2.1)
  have hle' :
      D.map (Ideal.Quotient.mk S.I) ≤ (P.map (Ideal.Quotient.mk S.I)).comap φ.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_comap]
    show φ (Ideal.Quotient.mk S.I a) ∈ _
    rw [hφ]
    exact Ideal.mem_map_of_mem _ (hle ha)
  obtain ⟨Q, hQP, hQ, conjInProof_4⟩ := isPrimeEqP φ.toRingHom hinj hint _ hle'
  have := hQ
  have hpushImpl : S.push (Q.comap (Ideal.Quotient.mk S.I)) = D := by
    ext a
    show Ideal.Quotient.mk S.I (bind₁ S.F a) ∈ Q ↔ a ∈ D
    rw [← hφ]
    show Ideal.Quotient.mk S.I a ∈ Q.comap φ.toRingHom ↔ a ∈ D
    rw [conjInProof_4, Ideal.mem_quotient_iff_mem h.2.1]
  have hIQ : S.I ≤ Q.comap (Ideal.Quotient.mk S.I) := fun a ha => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact Q.zero_mem
  have hDiv : S.IsPrimeTrdegCondition (Q.comap (Ideal.Quotient.mk S.I)) :=
    (S.pushIff_2 (Ideal.comap_isPrime _ Q) hIQ).mp (hpushImpl ▸ h)
  refine ⟨_, hDiv, (S.pushIff_9 hS hDiv).mp (hpushImpl ▸ he), fun a ha => ?_⟩
  exact (Ideal.mem_quotient_iff_mem hI).mp (hQP ha)
omit hS in
theorem rangeBound_96 {α : Type} (p : α → α) (K : Finset α) (φ : α → ℕ) (w : α → ℝ) (B Q : ℕ)
    (lam : ℝ)
    (hB : 1 ≤ B) (hlam : 1 ≤ lam) (O : α → Prop) (hO : ∀ y, O y → O (p y)) (hw : ∀ y, 1 ≤ w y)
    (hBBound_14 : ∀ y, O y → φ y ≤ B) (hOneIdentity_17 : ∀ y, O y → y ∉ K → φ y = 1)
    (hφw : ∀ y, O y → y ∈ K → Function.minimalPeriod p y = 0 → (φ y : ℝ) ≤ w y)
    (hQ : ∀ y ∈ K, Function.minimalPeriod p y ≤ Q)
    (hper : ∀ y, O y → y ∈ K → 0 < Function.minimalPeriod p y →
      ((∏ t ∈ Finset.range (Function.minimalPeriod p y), φ (p^[t] y) : ℕ) : ℝ) ≤
        lam ^ Function.minimalPeriod p y) (i : ℕ) :
    ∀ y, O y → ((∏ t ∈ Finset.range i, φ (p^[t] y) : ℕ) : ℝ) ≤
      (∏ t ∈ Finset.range i, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ i := by
  have hB' : (1 : ℝ) ≤ (B : ℝ) ^ Q := one_le_pow₀ (by exact_mod_cast hB)
  have hW : ∀ (j : ℕ) (z : α), 1 ≤ ∏ t ∈ Finset.range j, w (p^[t] z) := by
    intro j z
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.prod_range_succ]; exact one_le_mul_of_one_le_of_one_le ih (hw _)
  have hPowEqBy_786 : ∀ (t : ℕ) (z : α), O z → O (p^[t] z) := by
    intro t
    induction t with
    | zero => intro z hz; simpa using hz
    | succ t ih => intro z hz; rw [Function.iterate_succ_apply']; exact hO _ (ih z hz)
  have key : ∀ (a W IsOpenConvexCondition : ℝ) (m n : ℕ), a ≤ W * (B : ℝ) ^ Q * lam ^ m → 0 ≤ W → W ≤ IsOpenConvexCondition → m ≤ n →
      a ≤ IsOpenConvexCondition * (B : ℝ) ^ Q * lam ^ n := by
    intro a W IsOpenConvexCondition m n ha hPolynomialGtAlgebraMap hMulIdentity_14 hmn
    refine ha.trans ?_
    have h1 : lam ^ m ≤ lam ^ n := pow_le_pow_right₀ hlam hmn
    have h2 : (0 : ℝ) ≤ (B : ℝ) ^ Q := by positivity
    have h3 : (0 : ℝ) ≤ lam ^ m := by positivity
    calc W * (B : ℝ) ^ Q * lam ^ m ≤ IsOpenConvexCondition * (B : ℝ) ^ Q * lam ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMulIdentity_14 h2) h3
      _ ≤ IsOpenConvexCondition * (B : ℝ) ^ Q * lam ^ n := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hPolynomialGtAlgebraMap.trans hMulIdentity_14) h2)
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro y hy
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa using hB'
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hs : ∀ t, p^[t + 1] y = p^[t] (p y) := fun t => by
    rw [Function.iterate_add_apply, Function.iterate_one]
  by_cases hK : y ∈ K
  · by_cases hm : Function.minimalPeriod p y = 0
    · rw [Finset.prod_range_succ', Finset.prod_range_succ']
      simp only [hs, Function.iterate_zero_apply]
      push_cast
      have h1 := ih j (by omega) (p y) (hO y hy)
      have h2 := hφw y hy hK hm
      have h0 : (0 : ℝ) ≤ (∏ t ∈ Finset.range j, w (p^[t] (p y))) * (B : ℝ) ^ Q * lam ^ j := by
        have := hW j (p y); positivity
      push_cast at h1
      have h3 : (∏ t ∈ Finset.range j, (φ (p^[t] (p y)) : ℝ)) * (φ y : ℝ) ≤
          ((∏ t ∈ Finset.range j, w (p^[t] (p y))) * w y) * (B : ℝ) ^ Q * lam ^ j := by
        calc (∏ t ∈ Finset.range j, (φ (p^[t] (p y)) : ℝ)) * (φ y : ℝ)
            ≤ ((∏ t ∈ Finset.range j, w (p^[t] (p y))) * (B : ℝ) ^ Q * lam ^ j) * w y :=
              mul_le_mul h1 h2 (Nat.cast_nonneg _) h0
          _ = ((∏ t ∈ Finset.range j, w (p^[t] (p y))) * w y) * (B : ℝ) ^ Q * lam ^ j := by ring
      exact key _ _ _ j (j + 1) h3 (by have := hW j (p y); have := hw y; positivity) le_rfl
        (by omega)
    · have hπ : 0 < Function.minimalPeriod p y := Nat.pos_of_ne_zero hm
      set π := Function.minimalPeriod p y with mvPolynomialSubalgebraOpens
      have hfix : p^[π] y = y := (Function.isPeriodicPt_minimalPeriod p y).eq
      by_cases hle : π ≤ j + 1
      · obtain ⟨r, hr⟩ : ∃ r, j + 1 = π + r := ⟨j + 1 - π, by omega⟩
        have hshift : ∀ t, p^[π + t] y = p^[t] y := fun t => by
          rw [add_comm, Function.iterate_add_apply, hfix]
        rw [hr, Finset.prod_range_add, Finset.prod_range_add]
        simp only [hshift]
        push_cast
        have h1 := hper y hy hK hπ
        have h2 := ih r (by omega) y hy
        push_cast at h1 h2
        have hr0 : (0 : ℝ) ≤ ∏ t ∈ Finset.range r, (φ (p^[t] y) : ℝ) := by positivity
        have hWr := hW r y
        have hInlIdentity_30 := hW π y
        have h3 : (∏ t ∈ Finset.range π, (φ (p^[t] y) : ℝ)) *
            ∏ t ∈ Finset.range r, (φ (p^[t] y) : ℝ) ≤
            (∏ t ∈ Finset.range r, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ (π + r) := by
          calc (∏ t ∈ Finset.range π, (φ (p^[t] y) : ℝ)) * ∏ t ∈ Finset.range r, (φ (p^[t] y) : ℝ)
              ≤ lam ^ π * ((∏ t ∈ Finset.range r, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ r) :=
                mul_le_mul h1 h2 hr0 (by positivity)
            _ = (∏ t ∈ Finset.range r, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ (π + r) := by ring
        exact key _ _ _ (π + r) (π + r) h3 (by positivity)
          (le_mul_of_one_le_left (by positivity) hInlIdentity_30) le_rfl
      · have hbound : (∏ t ∈ Finset.range (j + 1), φ (p^[t] y)) ≤ B ^ Q := by
          refine (Finset.prod_le_pow_card _ _ B (fun t _ => hBBound_14 _ (hPowEqBy_786 t y hy))).trans ?_
          rw [Finset.card_range]
          exact Nat.pow_le_pow_right hB (by have := hQ y hK; omega)
        have h1 : ((∏ t ∈ Finset.range (j + 1), φ (p^[t] y) : ℕ) : ℝ) ≤
            1 * (B : ℝ) ^ Q * lam ^ 0 := by
          simp only [one_mul, pow_zero, mul_one]; exact_mod_cast hbound
        exact key _ _ _ 0 (j + 1) h1 zero_le_one (hW _ _) (Nat.zero_le _)
  · rw [Finset.prod_range_succ', Finset.prod_range_succ']
    simp only [hs, Function.iterate_zero_apply, hOneIdentity_17 y hy hK, mul_one]
    have h1 := ih j (by omega) (p y) (hO y hy)
    have hW' := hW j (p y)
    exact key _ _ _ j (j + 1) h1 (by positivity) (le_mul_of_one_le_right (by positivity) (hw y))
      (by omega)
theorem locLeLam : ∃ C lam : ℝ, 0 < lam ∧ lam < S.d ∧ ∀ (i e : ℕ) (D), S.IsPrimeTrdegCondition D → ¬ S.PushLamCondition D → S.Loc i D e →
    (e : ℝ) ≤ C * lam ^ i := by
  classical
  have hd : (2 : ℝ) ≤ S.d := by exact_mod_cast S.two_le
  have hex : ∀ D, ∃ e, S.IsPrimeTrdegCondition D → 0 < e ∧ e ≤ S.d ^ S.n ∧ S.Loc 1 D e := by
    intro D
    by_cases hD : S.IsPrimeTrdegCondition D
    · obtain ⟨e, he0, hed, hOneIdentity_13, -⟩ := S.algebraMapMemPolynomial hS 1 hD.1 hD.2.1
      exact ⟨e, fun _ => ⟨he0, by simpa using hed, hOneIdentity_13⟩⟩
    · exact ⟨1, fun h => absurd h hD⟩
  choose φ hφ using hex
  have huniq : ∀ (l : ℕ) (D) (e e' : ℕ), S.IsPrimeTrdegCondition D → S.Loc l D e → S.Loc l D e' → e = e' := by
    intro l D e e' hD he heImpl
    obtain ⟨e0, -, -, -, h0⟩ := S.algebraMapMemPolynomial hS l hD.1 hD.2.1
    rw [h0 e he, h0 e' heImpl]
  have hDiv : ∀ (t : ℕ) (D), S.IsPrimeTrdegCondition D → S.IsPrimeTrdegCondition (S.push^[t] D) := by
    intro t
    induction t with
    | zero => intro D hD; simpa using hD
    | succ t ih =>
      intro D hD
      rw [Function.iterate_succ_apply']
      exact (S.pushIff_2 (ih D hD).1 (ih D hD).2.1).2 (ih D hD)
  have hPushEqBy : ∀ (t : ℕ) (D), ¬ S.PushLamCondition D → ¬ S.PushLamCondition (S.push^[t] D) := by
    intro t D hD hE
    apply hD
    refine Set.Finite.subset hE ?_
    rintro D' ⟨hD', j, hj⟩
    exact ⟨hD', t + j, by rw [Function.iterate_add_apply, hj]⟩
  have hLocEqBy_2 : ∀ D, S.Loc 0 D 1 := by
    intro D Ω _ _ _ y O hy _
    have : S.isOpenMemTarget O 0 y = {y} := by
      ext y'
      simp only [isOpenMemTarget, Function.iterate_zero_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, h, -⟩; exact h
      · rintro rfl; exact ⟨hy.ge, rfl, fun i => by simp⟩
    rw [this, Set.ncard_singleton]
  have hprodImpl : ∀ (i : ℕ) (D), S.IsPrimeTrdegCondition D → S.Loc i D (∏ t ∈ Finset.range i, φ (S.push^[t] D)) := by
    intro i
    induction i with
    | zero => intro D _; simpa using hLocEqBy_2 D
    | succ i ih =>
      intro D hD
      rw [Finset.prod_range_succ]
      exact S.locInProof_29 hS (ih D hD) ((hφ _ (hDiv i D hD)).2.2)
  set K := (S.hcritAppIdentity hS).toFinset with hLogIdentity_4
  have hKmemImpl : ∀ D, D ∈ K ↔ S.IsPrimeTrdegCondition D ∧ S.LocGeneralPositionCondition D := fun D => by
    rw [hLogIdentity_4, Set.Finite.mem_toFinset]; exact Iff.rfl
  set Q := ∑ c ∈ K, Function.minimalPeriod S.push c with hQEqAdd
  have hQ : ∀ c ∈ K, Function.minimalPeriod S.push c ≤ Q := fun c hc =>
    Finset.single_le_sum (f := fun c => Function.minimalPeriod S.push c) (fun _ _ => Nat.zero_le _)
      hc
  set B := S.d ^ S.n with hBdefImpl
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by have := S.two_le; omega)
  set ε : ℝ := 1 / (((Q : ℝ) + 1) * (S.d : ℝ) ^ Q) with univErase_21
  have hε0 : 0 < ε := by positivity
  have hSubMemPow : ε ≤ 1 := by
    rw [univErase_21, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (S.d : ℝ) ^ Q := one_le_pow₀ (by linarith)
    nlinarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  set lam : ℝ := S.d - ε with hLamExp
  have hLamLeOne : 1 ≤ lam := by rw [hLamExp]; linarith
  have hLamIdentity_17 : lam < S.d := by rw [hLamExp]; linarith
  have hLamEqBy_7 : ∀ π : ℕ, π ≤ Q → (S.d : ℝ) ^ π - 1 ≤ lam ^ π := by
    intro π hAlgebraicNumbersEqBy_3
    have hd0Impl : (0 : ℝ) < S.d := by linarith
    have ha : (-2 : ℝ) ≤ -ε / S.d := by
      rw [le_div_iff₀ hd0Impl]; nlinarith
    have hb := one_add_mul_le_pow ha π
    have hl : lam = S.d * (1 + -ε / S.d) := by
      rw [hLamExp]; field_simp; ring
    have hpowImpl : (S.d : ℝ) ^ π ≤ (S.d : ℝ) ^ Q := pow_le_pow_right₀ (by linarith) hAlgebraicNumbersEqBy_3
    have hPderivIdentity_3 : (π : ℝ) * (S.d : ℝ) ^ π ≤ ((Q : ℝ) + 1) * (S.d : ℝ) ^ Q :=
      mul_le_mul (by exact_mod_cast (by omega : π ≤ Q + 1)) hpowImpl (by positivity) (by positivity)
    have finsuppSingle_53 : (π : ℝ) * ε * (S.d : ℝ) ^ π ≤ 1 := by
      rw [univErase_21]
      have hden : (0 : ℝ) < ((Q : ℝ) + 1) * (S.d : ℝ) ^ Q := by positivity
      rw [show (π : ℝ) * (1 / (((Q : ℝ) + 1) * (S.d : ℝ) ^ Q)) * (S.d : ℝ) ^ π =
        (π : ℝ) * (S.d : ℝ) ^ π / (((Q : ℝ) + 1) * (S.d : ℝ) ^ Q) by ring]
      rw [div_le_one hden]; exact hPderivIdentity_3
    have hdpImpl : (0 : ℝ) ≤ (S.d : ℝ) ^ π := by positivity
    have e1 : lam ^ π = (S.d : ℝ) ^ π * (1 + -ε / S.d) ^ π := by rw [hl, mul_pow]
    have e2 : (S.d : ℝ) ^ π * (1 + π * (-ε / S.d)) =
        (S.d : ℝ) ^ π - π * ε * (S.d : ℝ) ^ π / S.d := by
      field_simp
      ring
    have e3Impl : (π : ℝ) * ε * (S.d : ℝ) ^ π / S.d ≤ 1 := by
      rw [div_le_one hd0Impl]; linarith
    calc (S.d : ℝ) ^ π - 1 ≤ (S.d : ℝ) ^ π - π * ε * (S.d : ℝ) ^ π / S.d := by linarith
      _ = (S.d : ℝ) ^ π * (1 + π * (-ε / S.d)) := e2.symm
      _ ≤ (S.d : ℝ) ^ π * (1 + -ε / S.d) ^ π := mul_le_mul_of_nonneg_left hb hdpImpl
      _ = lam ^ π := e1.symm
  refine ⟨(B : ℝ) ^ K.card * (B : ℝ) ^ Q, lam, by linarith, hLamIdentity_17, ?_⟩
  intro i e D hD hE he
  have heq : e = ∏ t ∈ Finset.range i, φ (S.push^[t] D) := huniq i D _ _ hD he (hprodImpl i D hD)
  let O : Ideal S.R → Prop := fun y => S.IsPrimeTrdegCondition y ∧ ¬ S.PushLamCondition y
  have hO : ∀ y, O y → O (S.push y) := fun y hy => by
    refine ⟨?_, ?_⟩
    · simpa using hDiv 1 y hy.1
    · simpa using hPushEqBy 1 y hy.2
  let w : Ideal S.R → ℝ := fun y =>
    if y ∈ K ∧ Function.minimalPeriod S.push y = 0 then (B : ℝ) else 1
  have hw : ∀ y, 1 ≤ w y := fun y => by
    simp only [w]; split_ifs
    · exact_mod_cast hB
    · exact le_rfl
  have hBBound_14 : ∀ y, O y → φ y ≤ B := fun y hy => (hφ y hy.1).2.1
  have hOneIdentity_17 : ∀ y, O y → y ∉ K → φ y = 1 := fun y hy hIsIntegralIdentity => by
    have hnc : ¬ S.LocGeneralPositionCondition y := fun hc => hIsIntegralIdentity ((hKmemImpl y).2 ⟨hy.1, hc⟩)
    have h1 : S.Loc 1 y 1 := by simpa [LocGeneralPositionCondition] using hnc
    exact huniq 1 y _ _ hy.1 (hφ y hy.1).2.2 h1
  have hφw : ∀ y, O y → y ∈ K → Function.minimalPeriod S.push y = 0 → (φ y : ℝ) ≤ w y := by
    intro y hy hIsIntegralIdentity hm
    have hwy : w y = B := by simp [w, hIsIntegralIdentity, hm]
    rw [hwy]
    exact_mod_cast hBBound_14 y hy
  have hper : ∀ y, O y → y ∈ K → 0 < Function.minimalPeriod S.push y →
      ((∏ t ∈ Finset.range (Function.minimalPeriod S.push y), φ (S.push^[t] y) : ℕ) : ℝ) ≤
        lam ^ Function.minimalPeriod S.push y := by
    intro y hy hIsIntegralIdentity hπ
    set π := Function.minimalPeriod S.push y
    have hfix : S.push^[π] y = y := (Function.isPeriodicPt_minimalPeriod S.push y).eq
    have hl := hprodImpl π y hy.1
    obtain ⟨hle, hiff⟩ := S.iffPush hS hy.1 hfix hl
    have hNeInProof : (∏ t ∈ Finset.range π, φ (S.push^[t] y)) ≠ S.d ^ π := by
      intro h
      apply hy.2
      refine (S.pushIff hy.1).2 ⟨π, hπ, fun D' hD' => ⟨hiff.1 h D' hD', fun h' => h' ▸ hfix⟩⟩
    have hlt : (∏ t ∈ Finset.range π, φ (S.push^[t] y)) + 1 ≤ S.d ^ π := by
      have := lt_of_le_of_ne hle hNeInProof; omega
    have hlt' : ((∏ t ∈ Finset.range π, φ (S.push^[t] y) : ℕ) : ℝ) + 1 ≤ (S.d : ℝ) ^ π := by
      exact_mod_cast hlt
    have := hLamEqBy_7 π (hQ y hIsIntegralIdentity)
    linarith
  have hmainImpl :=
    rangeBound_96 S.push K φ w B Q lam hB hLamLeOne O hO hw hBBound_14 hOneIdentity_17 hφw hQ hper i D ⟨hD, hE⟩
  have hWleImpl : (∏ t ∈ Finset.range i, w (S.push^[t] D)) ≤ (B : ℝ) ^ K.card := by
    have hsplit : (∏ t ∈ Finset.range i, w (S.push^[t] D)) = (B : ℝ) ^ ((Finset.range i).filter
        (fun t => S.push^[t] D ∈ K ∧ Function.minimalPeriod S.push (S.push^[t] D) = 0)).card := by
      simp only [w]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [hsplit]
    refine pow_le_pow_right₀ (by exact_mod_cast hB) ?_
    refine Finset.card_le_card_of_injOn (fun t => S.push^[t] D) ?_ ?_
    · intro t ht
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht
      exact ht.2.1
    · intro t ht t' ht' httImpl
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht ht'
      simp only at httImpl
      by_contra hNeInProof
      rcases lt_or_gt_of_ne hNeInProof with hlt | hlt
      · have hp : Function.IsPeriodicPt S.push (t' - t) (S.push^[t] D) := by
          show S.push^[t' - t] (S.push^[t] D) = S.push^[t] D
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, httImpl]
        exact absurd ht.2.2 (Nat.pos_iff_ne_zero.1 (hp.minimalPeriod_pos (by omega)))
      · have hp : Function.IsPeriodicPt S.push (t - t') (S.push^[t'] D) := by
          show S.push^[t - t'] (S.push^[t'] D) = S.push^[t'] D
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, httImpl]
        exact absurd ht'.2.2 (Nat.pos_iff_ne_zero.1 (hp.minimalPeriod_pos (by omega)))
  rw [heq]
  refine hmainImpl.trans ?_
  have h0 : (0 : ℝ) ≤ (B : ℝ) ^ Q * lam ^ i := by positivity
  calc (∏ t ∈ Finset.range i, w (S.push^[t] D)) * (B : ℝ) ^ Q * lam ^ i
      = (∏ t ∈ Finset.range i, w (S.push^[t] D)) * ((B : ℝ) ^ Q * lam ^ i) := by ring
    _ ≤ (B : ℝ) ^ K.card * ((B : ℝ) ^ Q * lam ^ i) := mul_le_mul_of_nonneg_right hWleImpl h0
    _ = (B : ℝ) ^ K.card * (B : ℝ) ^ Q * lam ^ i := by ring
theorem locLePow {D} (h : S.IsPrimeTrdegCondition D) : ∃ c : ℕ, ∀ (l e : ℕ) (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (y : S.ι → Ω) (O : ValuationSubring Ω), S.GeneralPositionImpl y → S.Loc l D e →
      {y' | S.subringInProof_3 y' ∧ S.eNNRealIdentity^[l] y' = y ∧ OverValuationCondition O y' D}.ncard * S.d ^ l ≤ c * e * S.d ^ (l * S.n) := by
  classical
  obtain ⟨hAdjoinMembership, hID, htrImpl⟩ := h
  obtain ⟨m, hm, hmn⟩ : ∃ m : ℕ, Algebra.trdeg k (S.R ⧸ D) = m ∧ m + 1 = S.n := by
    have hlt : Algebra.trdeg k (S.R ⧸ D) < Cardinal.aleph0 := by
      by_contra hc'
      have hc := not_lt.1 hc'
      rw [Cardinal.add_one_of_aleph0_le hc] at htrImpl
      exact absurd (htrImpl ▸ hc) (not_le.2 (Cardinal.natCast_lt_aleph0 (n := S.n)))
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hlt
    refine ⟨m, hm, ?_⟩
    rw [hm] at htrImpl
    exact_mod_cast htrImpl
  obtain ⟨C, hC⟩ := S.ncardLePow_5 hAdjoinMembership hID hm
  refine ⟨C, fun l e Ω _ _ _ y O hy hl => ?_⟩
  have hpowImpl : S.d ^ (l * S.n) = S.d ^ (l * m) * S.d ^ l := by
    rw [← hmn, mul_add, mul_one, pow_add]
  rw [hpowImpl]
  set T := {y' | S.subringInProof_3 y' ∧ S.eNNRealIdentity^[l] y' = y ∧ OverValuationCondition O y' D} with hT
  rcases T.eq_empty_or_nonempty with hT0Impl | ⟨y0Impl, hy0⟩
  · rw [hT0Impl]; simp
  have hO : Over k O := hy0.2.2.1
  let φ : k →+* O := (algebraMap k Ω).codRestrict O hO
  let res : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  let _ : Algebra k (IsLocalRing.ResidueField O) := (res.comp φ).toAlgebra
  let evalInProof_34 : (S.ι → O) → (S.ι → O) := fun w i => eval₂ φ w (S.F i)
  have hsub : ∀ (w : S.ι → O) (P : S.R),
      ((eval₂ φ w P : O) : Ω) = aeval (fun i => (w i : Ω)) P := by
    intro w P
    have := MvPolynomial.eval₂_comp_left O.subtype φ w P
    rw [ValuationSubring.subtype_apply] at this
    rw [this, aeval_def]
    rfl
  have hres : ∀ (w : S.ι → O) (P : S.R),
      res (eval₂ φ w P) = aeval (fun i => res (w i)) P := by
    intro w P
    rw [MvPolynomial.eval₂_comp_left, aeval_def]
    rfl
  have hMinimalPeriod_14 : ∀ (j : ℕ) (w : S.ι → O),
      S.eNNRealIdentity^[j] (fun i => (w i : Ω)) = fun i => ((evalInProof_34^[j] w i : O) : Ω) := by
    intro j
    induction j with
    | zero => intro w; rfl
    | succ j ih =>
      intro w
      have step : S.eNNRealIdentity (fun i => (w i : Ω)) = fun i => ((evalInProof_34 w i : O) : Ω) :=
        funext fun i => (hsub w (S.F i)).symm
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step, ih]
  have hMinimalPeriod_8 : ∀ (j : ℕ) (w : S.ι → O),
      S.eNNRealIdentity^[j] (fun i => res (w i)) = fun i => res (evalInProof_34^[j] w i) := by
    intro j
    induction j with
    | zero => intro w; rfl
    | succ j ih =>
      intro w
      have step : S.eNNRealIdentity (fun i => res (w i)) = fun i => res (evalInProof_34 w i) :=
        funext fun i => (hres w (S.F i)).symm
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step, ih]
  let lift : (S.ι → Ω) → (S.ι → O) := fun x i =>
    if hx : x i ∈ O then ⟨x i, hx⟩ else 0
  have hlift : ∀ x : S.ι → Ω, (∀ i, x i ∈ O) → (fun i => (lift x i : Ω)) = x := by
    intro x hx
    funext i
    simp [lift, hx i]
  have hyO : ∀ y' ∈ T, ∀ i, y i ∈ O ∧ evalInProof_34^[l] (lift y') i = lift y i := by
    intro y' hy' i
    have h1 := hMinimalPeriod_14 l (lift y')
    rw [hlift y' hy'.2.2.2.1, hy'.2.1] at h1
    have h2 : y i = ((evalInProof_34^[l] (lift y') i : O) : Ω) := congrFun h1 i
    have hyi : y i ∈ O := h2 ▸ (evalInProof_34^[l] (lift y') i).2
    refine ⟨hyi, Subtype.ext ?_⟩
    rw [← h2]
    simp [lift, hyi]
  let red : (S.ι → Ω) → (S.ι → IsLocalRing.ResidueField O) := fun x i => res (lift x i)
  let z := red y
  let W := {w : S.ι → IsLocalRing.ResidueField O | D ≤ colLeSpan k w ∧ S.eNNRealIdentity^[l] w = z}
  have hW : ∀ y' ∈ T, red y' ∈ W := by
    intro y' hy'
    refine ⟨fun P hP => ?_, ?_⟩
    · show P ∈ RingHom.ker _
      rw [RingHom.mem_ker]
      have hvImpl := (hy'.2.2.2.2 P).1 hP
      have e1 := hsub (lift y') P
      rw [hlift y' hy'.2.2.2.1] at e1
      rw [← e1] at hvImpl
      have hm' := (ValuationSubring.valuation_lt_one_iff O _).2 hvImpl
      show aeval (fun i => res (lift y' i)) P = 0
      rw [← hres]
      exact (Ideal.Quotient.eq_zero_iff_mem).2 hm'
    · show S.eNNRealIdentity^[l] (fun i => res (lift y' i)) = fun i => res (lift y i)
      rw [hMinimalPeriod_8]
      funext i
      rw [(hyO y' hy' i).2]
  have hTfin : T.Finite := (S.sMembership l y).subset fun y' hy' => ⟨hy'.1, hy'.2.1⟩
  have hFiniteDimensionalIdentity : W.Finite := (S.sMembership l z).subset fun w hw => ⟨le_trans hID hw.1, hw.2⟩
  have hgen : ∀ (j : ℕ) (x : S.ι → Ω), S.subringInProof_3 x → S.GeneralPositionImpl (S.eNNRealIdentity^[j] x) → S.GeneralPositionImpl x := by
    intro j
    induction j with
    | zero => intro x _ hx; exact hx
    | succ j ih =>
      intro x hx hg
      rw [Function.iterate_succ_apply] at hg
      exact (S.generalPositionIff hx).1 (ih _ hx.eNNRealIdentity hg)
  have hSLeUniv : ∀ y' ∈ hTfin.toFinset,
      (hTfin.toFinset.filter fun a => red a = red y').card ≤ e := by
    intro y' hy'
    rw [Set.Finite.mem_toFinset] at hy'
    have valuationAlgebraMap_5 : (S.isOpenMemTarget O l y').ncard = e :=
      hl Ω y' O (hgen l y' hy'.1 (by rw [hy'.2.1]; exact hy)) hy'.2.2
    have hMinimalPeriod_2 : (S.isOpenMemTarget O l y').Finite :=
      (S.sMembership l (S.eNNRealIdentity^[l] y')).subset fun x hx => ⟨hx.1, hx.2.1⟩
    rw [← valuationAlgebraMap_5, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun a ha => ?_) hMinimalPeriod_2
    rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset] at ha
    obtain ⟨ha, hra⟩ := ha
    refine ⟨ha.1, by rw [ha.2.1, hy'.2.1], fun i => ?_⟩
    have hri : res (lift a i) = res (lift y' i) := congrFun hra i
    have hmxImpl := Ideal.Quotient.eq.1 hri
    have := (ValuationSubring.valuation_lt_one_iff O _).1 hmxImpl
    have singleIdentity : ((lift a i : O) : Ω) = a i := congrFun (hlift a ha.2.2.2.1) i
    have eyImpl : ((lift y' i : O) : Ω) = y' i := congrFun (hlift y' hy'.2.2.2.1) i
    simpa [singleIdentity, eyImpl] using this
  have himgImpl : ((hTfin.toFinset.image red : Finset _) : Set _) ⊆ W := by
    intro w hw
    rw [Finset.coe_image, Set.Finite.coe_toFinset] at hw
    obtain ⟨y', hy', rfl⟩ := hw
    exact hW y' hy'
  have hcard : T.ncard ≤ e * (C * S.d ^ (l * m)) := by
    rw [Set.ncard_eq_toFinset_card T hTfin]
    refine (Finset.card_le_mul_card_image (f := red) _ e fun b hb => ?_).trans
      (Nat.mul_le_mul_left e ?_)
    · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hb
      exact hSLeUniv y' hy'
    · calc (hTfin.toFinset.image red).card
          = (↑(hTfin.toFinset.image red) : Set (S.ι → IsLocalRing.ResidueField O)).ncard :=
            (Set.ncard_coe_finset _).symm
        _ ≤ W.ncard := Set.ncard_le_ncard himgImpl hFiniteDimensionalIdentity
        _ ≤ C * S.d ^ (l * m) := hC _ l z
  calc T.ncard * S.d ^ l ≤ e * (C * S.d ^ (l * m)) * S.d ^ l := Nat.mul_le_mul_right _ hcard
    _ = C * e * (S.d ^ (l * m) * S.d ^ l) := by ring
omit hS in
theorem aevalMemO_11 {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω} (hy : ∀ i, y i ∈ O) (P : S.R) :
    aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

omit hS in
theorem pushInProof_20 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : OverValuationCondition O y D) :
    OverValuationCondition O (S.eNNRealIdentity y) (S.push D) := by
  obtain ⟨hO, hy, hD⟩ := h
  refine ⟨hO, fun i => S.aevalMemO_11 hO hy _, fun P => ?_⟩
  rw [push, Ideal.mem_comap, hD, aeval_bind₁]
  rfl

omit hS in
theorem idealPush {O : ValuationSubring Ω} (l : ℕ) : ∀ {y : S.ι → Ω} {D : Ideal S.R}, OverValuationCondition O y D →
    OverValuationCondition O (S.eNNRealIdentity^[l] y) (S.push^[l] D) := by
  induction l with
  | zero => intro y D h; simpa using h
  | succ l ih =>
    intro y D h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (S.pushInProof_20 h)

omit hS in
theorem dIdentity_23 {O : ValuationSubring Ω} {y : S.ι → Ω} {D D' : Ideal S.R} (h : OverValuationCondition O y D)
    (h' : OverValuationCondition O y D') : D = D' := by
  ext P
  rw [h.2.2, h'.2.2]

omit hS in
theorem isPrimeLeD_2 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (hon : S.subringInProof_3 y)
    (h : OverValuationCondition O y D) : D.IsPrime ∧ S.I ≤ D := by
  obtain ⟨hO, hy, hD⟩ := h
  have hle : ∀ P : S.R, O.valuation (aeval y P) ≤ 1 := fun P =>
    (O.valuation_le_one_iff _).2 (S.aevalMemO_11 hO hy P)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, hD]
    simp
  · intro a b hab
    rw [hD, map_mul, Valuation.map_mul] at hab
    rw [hD, hD]
    by_contra hc
    push_neg at hc
    have ha : O.valuation (aeval y a) = 1 := le_antisymm (hle a) hc.1
    have hb : O.valuation (aeval y b) = 1 := le_antisymm (hle b) hc.2
    rw [ha, hb, one_mul] at hab
    exact lt_irrefl _ hab
  · intro P hP
    have h0 : aeval y P = 0 := RingHom.mem_ker.1 (hon hP)
    rw [hD, h0]
    simp

omit hS in
theorem pushBound_3 {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) :
    (S.push D).IsPrime ∧ S.I ≤ S.push D :=
  ⟨Ideal.IsPrime.comap _, fun P hP => h' (S.maps P hP)⟩

omit hS in
theorem pushBound_5 (l : ℕ) : ∀ {D : Ideal S.R}, D.IsPrime → S.I ≤ D →
    (S.IsPrimeTrdegCondition (S.push^[l] D) ↔ S.IsPrimeTrdegCondition D) := by
  induction l with
  | zero => intro D _ _; rfl
  | succ l ih =>
    intro D h h'
    obtain ⟨h1, h2⟩ := S.pushBound_3 h h'
    rw [Function.iterate_succ_apply, ih h1 h2, S.pushIff_2 h h']

theorem pushIff_5 (l : ℕ) : ∀ {D : Ideal S.R}, S.IsPrimeTrdegCondition D → (S.PushLamCondition (S.push^[l] D) ↔ S.PushLamCondition D) := by
  induction l with
  | zero => intro D _; rfl
  | succ l ih =>
    intro D h
    have hp : S.IsPrimeTrdegCondition (S.push D) := (S.pushIff_2 h.1 h.2.1).2 h
    rw [Function.iterate_succ_apply, ih hp, S.pushIff_9 hS h]

omit hS in
theorem pushIdentity_15 (c D : Ideal S.R) :
    {D' | ∃ j, S.push^[j] c = D' ∧ ∃ m, S.push^[m] D' = D}.Finite := by
  classical
  by_cases hT : ∃ t, S.push^[t] c = D
  swap
  · convert Set.finite_empty
    ext D'
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨j, rfl, m, hm⟩
    exact hT ⟨m + j, by rw [Function.iterate_add_apply]; exact hm⟩
  have ht0Impl : S.push^[Nat.find hT] c = D := Nat.find_spec hT
  by_cases hP : ∃ π, 0 < π ∧ S.push^[π] D = D
  · obtain ⟨π, hπ, hKaehlerDifferentialIdentity_3⟩ := hP
    have hper : Function.IsPeriodicPt S.push π D := hKaehlerDifferentialIdentity_3
    refine (((Set.finite_Iic (Nat.find hT)).image fun j => S.push^[j] c).union
      ((Set.finite_Iio π).image fun i => S.push^[i] D)).subset ?_
    rintro D' ⟨j, rfl, m, hm⟩
    by_cases hj : j ≤ Nat.find hT
    · exact Or.inl ⟨j, hj, rfl⟩
    · right
      refine ⟨(j - Nat.find hT) % π, Nat.mod_lt _ hπ, ?_⟩
      calc S.push^[(j - Nat.find hT) % π] D = S.push^[j - Nat.find hT] D := hper.iterate_mod_apply _
        _ = S.push^[j - Nat.find hT] (S.push^[Nat.find hT] c) := by rw [ht0Impl]
        _ = S.push^[j] c := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  · push_neg at hP
    refine ((Set.finite_Iic (Nat.find hT)).image fun j => S.push^[j] c).subset ?_
    rintro D' ⟨j, rfl, m, hm⟩
    refine ⟨j, ?_, rfl⟩
    rw [← Function.iterate_add_apply] at hm
    have hle : Nat.find hT ≤ m + j := Nat.find_min' hT hm
    by_contra hj
    simp only [Set.mem_Iic, not_le] at hj
    apply hP (m + j - Nat.find hT) (by omega)
    calc S.push^[m + j - Nat.find hT] D = S.push^[m + j - Nat.find hT] (S.push^[Nat.find hT] c) := by
          rw [ht0Impl]
      _ = S.push^[m + j] c := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
      _ = D := hm

omit hS in
theorem ncardBound_7 {α β : Type} (s : Finset β) (T : β → Set α) :
    (⋃ b ∈ s, T b).ncard ≤ ∑ b ∈ s, (T b).ncard := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

theorem subringGe [IsAlgClosed Ω] {y : S.ι → Ω} (hy : S.GeneralPositionImpl y) (O : ValuationSubring Ω) {D} (hD : S.IsPrimeTrdegCondition D) (hc : OverValuationCondition O y D)
    (he : ¬ S.PushLamCondition D) (C : Set (Ideal S.R)) (hC : C.Finite) (N : ℕ) : ∃ l₀, ∀ l ≥ l₀,
    N * {y' | S.subringInProof_3 y' ∧ S.eNNRealIdentity^[l] y' = y ∧ ∃ D', OverValuationCondition O y' D' ∧ ¬ S.LeadInlCarrier C D'}.ncard < S.d ^ (l * S.n) := by
  classical
  obtain ⟨Cb, lam, hLamNonneg_2, hLamIdentity_17, hb⟩ := S.locLeLam hS
  set Φ : Set (Ideal S.R) := {D' | D'.IsPrime ∧ S.I ≤ D' ∧ (∃ c ∈ C, ∃ j, S.push^[j] c = D') ∧
    ∃ m, S.push^[m] D' = D} with depInProof_147
  have hΦ : Φ.Finite := by
    refine (hC.biUnion fun c _ => S.pushIdentity_15 c D).subset ?_
    rintro D' ⟨-, -, ⟨c, hc, j, hj⟩, m, hm⟩
    exact Set.mem_biUnion hc ⟨j, hj, m, hm⟩
  have hdivImpl : ∀ D' ∈ Φ, S.IsPrimeTrdegCondition D' ∧ ¬ S.PushLamCondition D' := by
    rintro D' ⟨hp, hI, -, m, hm⟩
    have h1 : S.IsPrimeTrdegCondition D' := (S.pushBound_5 m hp hI).1 (by rw [hm]; exact hD)
    refine ⟨h1, fun h2 => he ?_⟩
    have h3 := (S.pushIff_5 hS m h1).2 h2
    rwa [hm] at h3
  let cf : Ideal S.R → ℕ := fun D' => if h : S.IsPrimeTrdegCondition D' then Classical.choose (S.locLePow hS h) else 0
  have hd0Impl : (0 : ℝ) < S.d := by
    have := S.two_le
    exact_mod_cast (show 0 < S.d by omega)
  set M0 : ℝ := max Cb 0 with hM0Impl
  set r : ℝ := lam / S.d with hr
  have hr0 : 0 ≤ r := div_nonneg hLamNonneg_2.le hd0Impl.le
  have hr1 : r < 1 := (div_lt_one hd0Impl).2 hLamIdentity_17
  set K : ℝ := N * ((∑ D' ∈ hΦ.toFinset, cf D' : ℕ) : ℝ) * M0 with hK
  have hlim : Tendsto (fun l : ℕ => K * r ^ l) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul K
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds one_pos))
  refine ⟨l₀, fun l hl => ?_⟩
  let T : Ideal S.R → Set (S.ι → Ω) := fun D' => {y' | S.subringInProof_3 y' ∧ S.eNNRealIdentity^[l] y' = y ∧ OverValuationCondition O y' D'}
  have hsub : {y' | S.subringInProof_3 y' ∧ S.eNNRealIdentity^[l] y' = y ∧ ∃ D', OverValuationCondition O y' D' ∧ ¬ S.LeadInlCarrier C D'} ⊆
      ⋃ D' ∈ hΦ.toFinset, T D' := by
    rintro y' ⟨hon, happ, D', hc', hf⟩
    have hpr := S.isPrimeLeD_2 hon hc'
    have hpushImpl : S.push^[l] D' = D := by
      have h4 := S.idealPush l hc'
      rw [happ] at h4
      exact S.dIdentity_23 h4 hc
    simp only [LeadInlCarrier] at hf
    push_neg at hf
    obtain ⟨j, c, hcCImpl, hj⟩ := hf
    exact Set.mem_iUnion₂.2 ⟨D', hΦ.mem_toFinset.2 ⟨hpr.1, hpr.2, ⟨c, hcCImpl, j, hj⟩, l, hpushImpl⟩,
      ⟨hon, happ, hc'⟩⟩
  have hfin : (⋃ D' ∈ hΦ.toFinset, T D').Finite :=
    (S.sMembership l y).subset (Set.iUnion₂_subset fun D' _ y' hy' => ⟨hy'.1, hy'.2.1⟩)
  have hcountImpl : {y' | S.subringInProof_3 y' ∧ S.eNNRealIdentity^[l] y' = y ∧ ∃ D', OverValuationCondition O y' D' ∧ ¬ S.LeadInlCarrier C D'}.ncard ≤
      ∑ D' ∈ hΦ.toFinset, (T D').ncard :=
    (Set.ncard_le_ncard hsub hfin).trans (ncardBound_7 _ _)
  have hper : ∀ D' ∈ hΦ.toFinset,
      ((T D').ncard : ℝ) ≤ cf D' * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n) := by
    intro D' hD'
    obtain ⟨hRangeNotMem, hNeInProof⟩ := hdivImpl D' (hΦ.mem_toFinset.1 hD')
    obtain ⟨e, -, -, hloc, -⟩ := S.algebraMapMemPolynomial hS l hRangeNotMem.1 hRangeNotMem.2.1
    have hDifPosIdentity_3 : cf D' = Classical.choose (S.locLePow hS hRangeNotMem) := dif_pos hRangeNotMem
    have h1 := Classical.choose_spec (S.locLePow hS hRangeNotMem) l e Ω y O hy hloc
    rw [← hDifPosIdentity_3] at h1
    have h1Impl : ((T D').ncard : ℝ) * (S.d : ℝ) ^ l ≤ cf D' * e * (S.d : ℝ) ^ (l * S.n) := by
      exact_mod_cast h1
    have h2 : (e : ℝ) ≤ M0 * lam ^ l :=
      (hb l e D' hRangeNotMem hNeInProof hloc).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hLamNonneg_2.le _))
    have hdl : (0 : ℝ) < (S.d : ℝ) ^ l := pow_pos hd0Impl _
    have hrlImpl : r ^ l * (S.d : ℝ) ^ l = lam ^ l := by
      rw [← mul_pow, hr, div_mul_cancel₀ _ hd0Impl.ne']
    have key : (cf D' : ℝ) * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n) * (S.d : ℝ) ^ l =
        cf D' * (M0 * lam ^ l) * (S.d : ℝ) ^ (l * S.n) := by
      linear_combination ((cf D' : ℝ) * M0 * (S.d : ℝ) ^ (l * S.n)) * hrlImpl
    refine le_of_mul_le_mul_right ?_ hdl
    rw [key]
    refine h1Impl.trans ?_
    have hM : (0 : ℝ) ≤ M0 := le_max_right _ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
      (pow_nonneg hd0Impl.le _)
  have hsum : (N : ℝ) * ({y' | S.subringInProof_3 y' ∧ S.eNNRealIdentity^[l] y' = y ∧ ∃ D', OverValuationCondition O y' D' ∧ ¬ S.LeadInlCarrier C D'}.ncard : ℝ) ≤
      K * r ^ l * (S.d : ℝ) ^ (l * S.n) := by
    have hs : ∑ D' ∈ hΦ.toFinset, ((cf D' : ℝ) * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n)) =
        (∑ D' ∈ hΦ.toFinset, (cf D' : ℝ)) * (M0 * r ^ l * (S.d : ℝ) ^ (l * S.n)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    calc (N : ℝ) * ({y' | S.subringInProof_3 y' ∧ S.eNNRealIdentity^[l] y' = y ∧ ∃ D', OverValuationCondition O y' D' ∧ ¬ S.LeadInlCarrier C D'}.ncard : ℝ)
        ≤ N * ∑ D' ∈ hΦ.toFinset, ((T D').ncard : ℝ) := by
          gcongr
          exact_mod_cast hcountImpl
      _ ≤ N * ∑ D' ∈ hΦ.toFinset, ((cf D' : ℝ) * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n)) := by
          gcongr with D' hD'
          exact hper D' hD'
      _ = K * r ^ l * (S.d : ℝ) ^ (l * S.n) := by
          rw [hs, hK]
          push_cast
          ring
  have hX : (0 : ℝ) < (S.d : ℝ) ^ (l * S.n) := pow_pos hd0Impl _
  have hlt : K * r ^ l < 1 := hl₀ l hl
  have hfinalImpl := hsum.trans_lt (mul_lt_of_lt_one_left hX hlt)
  exact_mod_cast hfinalImpl
omit hS [IsAlgClosed k] in
theorem aevalMemO_7 {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (h : ∀ i, y i ∈ O) (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa [map_add] using add_mem hp hq
  | mul_X p i hp => simpa [map_mul] using mul_mem hp (h i)

omit hS [IsAlgClosed k] in
theorem existsIdealMvPolynomial_2 {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (h : ∀ i, y i ∈ O) : ∃ P : Ideal (MvPolynomial ι k), OverValuationCondition O y P := by
  refine ⟨{ carrier := {P | O.valuation (aeval y P) < 1}
            zero_mem' := by simp
            add_mem' := fun {a b} ha hb => ?_
            smul_mem' := fun c a ha => ?_ }, hO, h, fun P => Iff.rfl⟩
  · show O.valuation (aeval y (a + b)) < 1
    rw [map_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)
  · show O.valuation (aeval y (c * a)) < 1
    rw [map_mul, Valuation.map_mul]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (aevalMemO_7 hO h c))) ha

omit hS [IsAlgClosed k] in
theorem isPrimeInProof_14 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {P : Ideal (MvPolynomial ι k)} (hc : OverValuationCondition O y P) : P.IsPrime := by
  refine ⟨fun h1 => ?_, fun {a b} hab => ?_⟩
  · have := (hc.2.2 1).1 (by rw [h1]; exact Submodule.mem_top)
    simp at this
  · rw [hc.2.2, map_mul, Valuation.map_mul] at hab
    rw [hc.2.2, hc.2.2]
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    have ha := le_antisymm ((O.valuation_le_one_iff _).2 (aevalMemO_7 hc.1 hc.2.1 a)) hn.1
    have hb := le_antisymm ((O.valuation_le_one_iff _).2 (aevalMemO_7 hc.1 hc.2.1 b)) hn.2
    rw [ha, hb, one_mul] at hab
    exact lt_irrefl _ hab

omit hS [IsAlgClosed k] in
theorem pIdentity_78 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {P P' : Ideal (MvPolynomial ι k)} (hc : OverValuationCondition O y P) (hc' : OverValuationCondition O y P') : P = P' :=
  Ideal.ext fun Q => (hc.2.2 Q).trans (hc'.2.2 Q).symm

omit hS [IsAlgClosed k] in
theorem pushInProof_24 {O : ValuationSubring Ω} {y : S.ι → Ω} {P : Ideal S.R}
    (hc : OverValuationCondition O y P) : OverValuationCondition O (S.eNNRealIdentity y) (S.push P) := by
  refine ⟨hc.1, fun i => aevalMemO_7 hc.1 hc.2.1 (S.F i), fun Q => ?_⟩
  show Q ∈ P.comap (bind₁ S.F) ↔ _
  rw [Ideal.mem_comap, hc.2.2, MvPolynomial.aeval_bind₁]
  rfl

omit hS in
theorem oMembership_47 {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω}
    (hy : S.subringInProof_3 y) (h : ∀ i, S.eNNRealIdentity y i ∈ O) (i : S.ι) : y i ∈ O := by
  refine (ValuationHeightToolkit.D.isIntegralIffMonic _ _).1 (S.isIntegralAdjoin_6 hy i) O fun a ha => ?_
  rw [Algebra.adjoin_range_eq_range_aeval] at ha
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 ha
  exact aevalMemO_7 hO h P

omit hS in
theorem generalPosition_19 {y : S.ι → Ω} (hy : S.GeneralPositionImpl y) (l : ℕ) : S.GeneralPositionImpl (S.eNNRealIdentity^[l] y) := by
  induction l with
  | zero => exact hy
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.generalPositionIff (le_of_eq (Eq.symm ih))).2 ih

theorem pushDetIdentity {y : S.ι → Ω} (hy : S.GeneralPositionImpl y) {O : ValuationSubring Ω} (l : ℕ) :
    ∀ {D}, S.IsPrimeTrdegCondition D → OverValuationCondition O (S.eNNRealIdentity^[l] y) D → S.LeadInlCarrier (S.push '' {c | S.IsPrimeTrdegCondition c ∧ S.LocGeneralPositionCondition c}) D →
      ValuationCondition_18 O (S.detIdentity_2 y) (S.detIdentity_2 (S.eNNRealIdentity^[l] y)) := by
  induction l with
  | zero => intro D _ _ _ a ha; exact ⟨a, ha, rfl⟩
  | succ l ih =>
    intro D hD hc hf
    have hz : S.GeneralPositionImpl (S.eNNRealIdentity^[l] y) := S.generalPosition_19 hy l
    rw [Function.iterate_succ_apply'] at hc ⊢
    have hmem : ∀ i, S.eNNRealIdentity^[l] y i ∈ O :=
      S.oMembership_47 hc.1 (le_of_eq (Eq.symm hz)) hc.2.1
    obtain ⟨D', hc'⟩ := existsIdealMvPolynomial_2 hc.1 hmem
    have hpushImpl : S.push D' = D := pIdentity_78 (S.pushInProof_24 hc') hc
    have hprime : D'.IsPrime := isPrimeInProof_14 hc'
    have hI : S.I ≤ D' := fun P hP => by
      have h0 : P ∈ colLeSpan k (S.eNNRealIdentity^[l] y) := by
        rw [show colLeSpan k (S.eNNRealIdentity^[l] y) = S.I from hz]; exact hP
      have h0Impl : aeval (S.eNNRealIdentity^[l] y) P = 0 := RingHom.mem_ker.1 h0
      rw [hc'.2.2, h0Impl, Valuation.map_zero]
      exact zero_lt_one
    have hD' : S.IsPrimeTrdegCondition D' := (S.pushIff_2 hprime hI).1 (hpushImpl ▸ hD)
    have hf' : S.LeadInlCarrier (S.push '' {c | S.IsPrimeTrdegCondition c ∧ S.LocGeneralPositionCondition c}) D' := fun j c hcCImpl hj =>
      hf (j + 1) c hcCImpl (by rw [Function.iterate_succ_apply', hj, hpushImpl])
    have hnc : S.Loc 1 D' 1 := by
      by_contra hn
      exact hf 0 (S.push D') ⟨D', ⟨hD', hn⟩, rfl⟩ hpushImpl
    obtain ⟨u, -, -, -, hallImpl, -, a, ha, hau⟩ := S.valuationIdentity_109 hS hz hD' hc' hnc
    intro x hx
    obtain ⟨b, hb, hxb⟩ := ih hD' hc' hf' x hx
    by_cases hb0Impl : b = 0
    · exact ⟨0, zero_mem _, by rw [hxb, hb0Impl]⟩
    obtain ⟨n, hn⟩ := hallImpl b hb hb0Impl
    refine ⟨a ^ n, zpow_mem ha n, ?_⟩
    rw [hxb, hn, map_zpow₀, hau, pow_one]

theorem detIdentity_75 {l : ℕ} {y : S.ι → Ω} (hy : S.GeneralPositionImpl y) {O : ValuationSubring Ω} {D} (hD : S.IsPrimeTrdegCondition D)
    (hc : OverValuationCondition O (S.eNNRealIdentity^[l] y) D) (hf : S.LeadInlCarrier (S.push '' {c | S.IsPrimeTrdegCondition c ∧ S.LocGeneralPositionCondition c}) D) :
    ValuationCondition_18 O (S.detIdentity_2 y) (S.detIdentity_2 (S.eNNRealIdentity^[l] y)) :=
  S.pushDetIdentity hS hy l hD hc hf
theorem pushIff_3 (j : ℕ) (D : Ideal S.R) (h : D.IsPrime) (hI : S.I ≤ D) :
    (S.push^[j] D).IsPrime ∧ S.I ≤ S.push^[j] D ∧ (S.IsPrimeTrdegCondition (S.push^[j] D) ↔ S.IsPrimeTrdegCondition D) ∧
      (S.IsPrimeTrdegCondition D → (S.PushLamCondition (S.push^[j] D) ↔ S.PushLamCondition D)) := by
  induction j with
  | zero => exact ⟨h, hI, Iff.rfl, fun _ => Iff.rfl⟩
  | succ j ih =>
    obtain ⟨hp, hI', hd, he⟩ := ih
    rw [Function.iterate_succ_apply']
    have hp2 : (S.push (S.push^[j] D)).IsPrime := by
      have := hp
      show (Ideal.comap (bind₁ S.F) (S.push^[j] D)).IsPrime
      exact Ideal.comap_isPrime _ _
    have hI2 : S.I ≤ S.push (S.push^[j] D) := fun P hP => Ideal.mem_comap.mpr (hI' (S.maps P hP))
    refine ⟨hp2, hI2, (S.pushIff_2 hp hI').trans hd, fun hD => ?_⟩
    exact (S.pushIff_9 hS (hd.2 hD)).trans (he hD)

theorem ncardLeLam : ∃ C lam : ℝ, 0 < lam ∧ lam < S.d ∧ ∀ (i : ℕ) (D), S.IsPrimeTrdegCondition D → ¬ S.PushLamCondition D → ∃ ρ ∉ D,
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (O : ValuationSubring Ω) (P), S.subringInProof_3 y → OverValuationCondition O y P →
      ρ ∉ S.push^[i] P → ((S.isOpenMemTarget O i y).ncard : ℝ) ≤ C * lam ^ i := by
  obtain ⟨C, lam, h0, hd, hb⟩ := S.locLeLam hS
  refine ⟨max C 0, lam, h0, hd, fun i D hD hE => ?_⟩
  have hx : 0 ≤ max C 0 * lam ^ i := mul_nonneg (le_max_right _ _) (pow_nonneg h0.le _)
  obtain ⟨ρ, hρ, H⟩ := S.ncardBound_10 hS (l := i) (Λ := ⌊max C 0 * lam ^ i⌋₊) hD.1 hD.2.1 (by
    intro D' e hp hI hpushImpl hloc
    obtain ⟨-, -, hdivImpl, hexc⟩ := S.pushIff_3 hS i D' hp hI
    have hD' : S.IsPrimeTrdegCondition D' := hdivImpl.1 (by rw [hpushImpl]; exact hD)
    have hEImpl : ¬ S.PushLamCondition D' := fun h => by
      have h2 := (hexc hD').2 h
      rw [hpushImpl] at h2
      exact hE h2
    apply Nat.le_floor
    exact (hb i e D' hD' hEImpl hloc).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg h0.le _)))
  refine ⟨ρ, hρ, fun Ω _ _ y O P hy hc hP => ?_⟩
  have h1 := H Ω y O P hy hc hP
  calc ((S.isOpenMemTarget O i y).ncard : ℝ) ≤ (⌊max C 0 * lam ^ i⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ max C 0 * lam ^ i := Nat.floor_le hx
omit hS in
theorem powIdentity_1125 {y : ℤ → S.ι → Ω} (hy : S.GeneralPositionIdealCondition y) (a : ℤ) (l : ℕ) :
    S.eNNRealIdentity^[l] (y (a + l)) = y a := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    have h : S.eNNRealIdentity (y (a + ((l + 1 : ℕ) : ℤ))) = y (a + l) := by
      rw [show a + ((l + 1 : ℕ) : ℤ) = a + l + 1 by push_cast; ring]
      exact hy.2 (a + l)
    rw [h, ih]

omit hS in
theorem powIdentity_708 (τ : Ω ≃ₐ[k] Ω) (Y : S.ι → Ω) (l : ℕ) :
    τ ∘ S.eNNRealIdentity^[l] Y = S.eNNRealIdentity^[l] (τ ∘ Y) := by
  induction l generalizing Y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    congr 1
    funext i
    exact MvPolynomial.comp_aeval_apply Y τ.toAlgHom (S.F i)

omit hS in
theorem ringHomMemKerEq_4 (τ : Ω ≃ₐ[k] Ω) (Y : S.ι → Ω) : colLeSpan k (τ ∘ Y) = colLeSpan k Y := by
  ext P
  simp only [colLeSpan, RingHom.mem_ker]
  rw [show (aeval (τ ∘ Y) : S.R →ₐ[k] Ω) P = τ (aeval Y P) from
    (MvPolynomial.comp_aeval_apply Y τ.toAlgHom P).symm]
  exact map_eq_zero_iff τ τ.injective

omit hS in
theorem generalPosition_20 (l : ℕ) {Y : S.ι → Ω} (h : S.subringInProof_3 Y) (hg : S.GeneralPositionImpl (S.eNNRealIdentity^[l] Y)) :
    S.GeneralPositionImpl Y := by
  induction l generalizing Y with
  | zero => exact hg
  | succ l ih =>
    rw [Function.iterate_succ_apply] at hg
    exact (S.generalPositionIff h).1 (ih h.eNNRealIdentity hg)

omit hS in
theorem oMembership_50 (O : ValuationSubring Ω) (hO : Over k O) (l : ℕ) {Y : S.ι → Ω}
    (h : S.subringInProof_3 Y) (hY : ∀ i, S.eNNRealIdentity^[l] Y i ∈ O) : ∀ i, Y i ∈ O := by
  induction l generalizing Y with
  | zero => exact hY
  | succ l ih =>
    simp only [Function.iterate_succ_apply] at hY
    have h1 : ∀ j, S.eNNRealIdentity Y j ∈ O := ih h.eNNRealIdentity hY
    intro i
    let A : Subalgebra k Ω := { O.toSubring with algebraMap_mem' := hO }
    have hA : Algebra.adjoin k (Set.range (S.eNNRealIdentity Y)) ≤ A :=
      Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact h1 j)
    exact (ValuationHeightToolkit.D.isIntegralIffMonic _ (Y i)).1 (S.isIntegralAdjoin_6 h i) O (fun x hx => hA hx)

omit hS in
theorem existsIdeal (O : ValuationSubring Ω) (hO : Over k O) {Y : S.ι → Ω}
    (hY : ∀ i, Y i ∈ O) : ∃ D' : Ideal S.R, OverValuationCondition O Y D' := by
  let A : Subalgebra k Ω := { O.toSubring with algebraMap_mem' := hO }
  have hA : Algebra.adjoin k (Set.range Y) ≤ A :=
    Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hY j)
  have hm : ∀ P : S.R, aeval Y P ∈ O := fun P =>
    hA (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  refine ⟨
    { carrier := {P | O.valuation (aeval Y P) < 1}
      add_mem' := ?_
      zero_mem' := ?_
      smul_mem' := ?_ }, hO, hY, fun P => Iff.rfl⟩
  · intro P Q hP hQ
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact lt_of_le_of_lt (O.valuation.map_add _ _) (max_lt hP hQ)
  · simp
  · intro c P hP
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
    have h1 : O.valuation (aeval Y c) ≤ 1 := (O.valuation_le_one_iff _).2 (hm c)
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hP

omit hS in
theorem existsAlgEquivOfRingEquiv {K' : Type} [Field K'] [Algebra K' Ω] (σ : Ω ≃ₐ[K'] Ω)
    (h : ∀ c : k, ∃ c' : K', algebraMap K' Ω c' = algebraMap k Ω c) :
    ∃ τ : Ω ≃ₐ[k] Ω, ∀ x, τ x = σ x :=
  ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun c => by
      obtain ⟨c', hc'⟩ := h c
      rw [← hc']
      exact σ.commutes c'), fun _ => rfl⟩

omit hS in
theorem existsAlgEquivOfRingEquiv_2 (E : IntermediateField k Ω) (τ : Ω ≃ₐ[k] Ω) (h : ∀ x ∈ E, τ x = x) :
    ∃ σ : Ω ≃ₐ[E] Ω, ∀ x, σ x = τ x :=
  ⟨AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) (fun c => h _ c.2), fun _ => rfl⟩

omit hS in
theorem xIdentity_213 (τ : Ω ≃ₐ[k] Ω) (s : Set Ω) (h : ∀ x ∈ s, τ x = x) :
    ∀ x ∈ adjoin k s, τ x = x := by
  have hle : adjoin k s ≤ fixedField (Subgroup.zpowers τ) := by
    rw [adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe, mem_fixedField_iff]
    intro f hf
    have hτ : τ ∈ MulAction.stabilizer (Ω ≃ₐ[k] Ω) x := by
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
      exact h x hx
    have := MulAction.mem_stabilizer_iff.1 (Subgroup.zpowers_le.2 hτ hf)
    rwa [AlgEquiv.smul_def] at this
  intro x hx
  exact (mem_fixedField_iff _ x).1 (hle hx) τ (Subgroup.mem_zpowers τ)

theorem qEqZero [IsAlgClosed Ω] {y : ℤ → S.ι → Ω} (hy : S.GeneralPositionIdealCondition y) (a : ℤ) (O : ValuationSubring Ω) {D} (hD : S.IsPrimeTrdegCondition D)
    (hc : OverValuationCondition O (y a) D) (he : ¬ S.PushLamCondition D) (L : Finset Ω) (C : Set (Ideal S.R)) (hC : C.Finite) : ∃ b₀, ∀ b ≥ b₀,
    ∃ (τ : Ω ≃ₐ[k] Ω) (D' : Ideal S.R), (∀ x ∈ L, τ x = x) ∧ (∀ i, τ (y a i) = y a i) ∧ OverValuationCondition O (τ ∘ y b) D' ∧
      S.LeadInlCarrier C D' := by
  classical
  obtain ⟨N, -, hN⟩ := ValuationHeightToolkit.D.finrankLeAdjoin (k := S.detIdentity_2 (y a)) L
  obtain ⟨l₀, hl₀⟩ := S.subringGe hS (hy.1 a) O hD hc he C hC N
  refine ⟨a + l₀, fun b hb => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, b = a + l := ⟨(b - a).toNat, by omega⟩
  have hll : l₀ ≤ l := by omega
  have hLamIdentity : S.eNNRealIdentity^[l] (y (a + l)) = y a := S.powIdentity_1125 hy a l
  have hSubringEqAdd : S.subringInProof_3 (y (a + l)) := (hy.1 (a + l)).ge
  have hsep : ∀ i, IsSeparable (S.detIdentity_2 (y a)) (y (a + l) i) := fun i => by
    have := (S.isSeparableLePow hS hSubringEqAdd l i).1
    rwa [hLamIdentity] at this
  have hint : ∀ x ∈ Set.range (y (a + l)), IsIntegral (S.detIdentity_2 (y a)) x := by
    rintro _ ⟨i, rfl⟩
    exact (hsep i).isIntegral
  have : FiniteDimensional (S.detIdentity_2 (y a)) (adjoin (S.detIdentity_2 (y a)) (Set.range (y (a + l)))) :=
    IntermediateField.finiteDimensional_adjoin hint
  have : Algebra.IsSeparable (S.detIdentity_2 (y a)) (adjoin (S.detIdentity_2 (y a)) (Set.range (y (a + l)))) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable _ _).2
      (by rintro _ ⟨i, rfl⟩; exact hsep i)
  have intermediateFieldInProof_132 := hN (adjoin (S.detIdentity_2 (y a)) (Set.range (y (a + l)))) inferInstance inferInstance
  have hUnivEqBy := ValuationHeightToolkit.D.ncardEqFinrank (k := S.detIdentity_2 (y a)) (y (a + l)) hsep
  have hsepK : ∀ i, IsSeparable (adjoin (S.detIdentity_2 (y a)) (L : Set Ω)) (y (a + l) i) :=
    fun i => (hsep i).tower_top _
  have hIdealIdentity_19 := ValuationHeightToolkit.D.ncardEqFinrank (k := adjoin (S.detIdentity_2 (y a)) (L : Set Ω)) (y (a + l)) hsepK
  have hrel : (adjoin (S.detIdentity_2 (y a)) (L : Set Ω)).relfinrank (adjoin (S.detIdentity_2 (y a)) (L : Set Ω) ⊔
      adjoin (S.detIdentity_2 (y a)) (Set.range (y (a + l)))) = Module.finrank
      (adjoin (S.detIdentity_2 (y a)) (L : Set Ω)) (adjoin (adjoin (S.detIdentity_2 (y a)) (L : Set Ω))
        (Set.range (y (a + l)))) := by
    rw [relfinrank_eq_finrank_of_le le_sup_left]
    have heq : extendScalars (le_sup_left : adjoin (S.detIdentity_2 (y a)) (L : Set Ω) ≤
        adjoin (S.detIdentity_2 (y a)) (L : Set Ω) ⊔ adjoin (S.detIdentity_2 (y a)) (Set.range (y (a + l)))) =
        adjoin (adjoin (S.detIdentity_2 (y a)) (L : Set Ω)) (Set.range (y (a + l))) :=
      restrictScalars_injective (S.detIdentity_2 (y a)) (by
        rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup])
    rw [heq]
  have hSLeUniv : {y' | S.subringInProof_3 y' ∧ S.eNNRealIdentity^[l] y' = y a} ⊆
      {y' | ∃ τ : Ω ≃ₐ[S.detIdentity_2 (y a)] Ω, y' = τ ∘ y (a + l)} := by
    rintro y' ⟨hon, hap⟩
    have hg : S.GeneralPositionImpl y' := S.generalPosition_20 l hon (by rw [hap]; exact hy.1 a)
    obtain ⟨τ, hτ⟩ := ValuationHeightToolkit.D.subgroupEquiv_2 (k := k) (show colLeSpan k (y (a + l)) = colLeSpan k y' by
      rw [hy.1 (a + l), hg])
    have hRange_3 : ∀ x ∈ Set.range (y a), τ x = x := by
      rintro _ ⟨i, rfl⟩
      have h1 := S.powIdentity_708 τ (y (a + l)) l
      rw [hLamIdentity, hτ, hap] at h1
      exact congrFun h1 i
    obtain ⟨σ, hσ⟩ := existsAlgEquivOfRingEquiv_2 (S.detIdentity_2 (y a)) τ (xIdentity_213 τ _ hRange_3)
    exact ⟨σ, by rw [← hτ]; funext i; exact (hσ _).symm⟩
  have hDetIdentityEqBy : {y' | ∃ τ : Ω ≃ₐ[S.detIdentity_2 (y a)] Ω, y' = τ ∘ y (a + l)}.Finite := by
    apply Set.finite_of_ncard_pos
    rw [hUnivEqBy]
    exact Module.finrank_pos
  have hHasFiniteSupportGt : {y' | S.subringInProof_3 y' ∧ S.eNNRealIdentity^[l] y' = y a ∧ ∃ D', OverValuationCondition O y' D' ∧ ¬ S.LeadInlCarrier C D'}.Finite :=
    (S.sMembership l (y a)).subset (fun y' h => ⟨h.1, h.2.1⟩)
  by_contra hno
  push Not at hno
  have hsub : {y' | ∃ σ : Ω ≃ₐ[adjoin (S.detIdentity_2 (y a)) (L : Set Ω)] Ω, y' = σ ∘ y (a + l)} ⊆
      {y' | S.subringInProof_3 y' ∧ S.eNNRealIdentity^[l] y' = y a ∧ ∃ D', OverValuationCondition O y' D' ∧ ¬ S.LeadInlCarrier C D'} := by
    rintro y' ⟨σ, rfl⟩
    obtain ⟨τ, hτ⟩ := existsAlgEquivOfRingEquiv σ
      (fun c => ⟨algebraMap (S.detIdentity_2 (y a)) (adjoin (S.detIdentity_2 (y a)) (L : Set Ω))
        (algebraMap k (S.detIdentity_2 (y a)) c), rfl⟩)
    have hfunImpl : ⇑τ ∘ y (a + l) = ⇑σ ∘ y (a + l) := funext fun i => hτ _
    have hAdjoinDetIdentity : ∀ x ∈ adjoin (S.detIdentity_2 (y a)) (L : Set Ω), σ x = x :=
      fun x hx => σ.commutes ⟨x, hx⟩
    have hL : ∀ x ∈ L, τ x = x := fun x hx => by
      rw [hτ]; exact hAdjoinDetIdentity x (subset_adjoin _ _ (Finset.mem_coe.2 hx))
    have ha : ∀ i, τ (y a i) = y a i := fun i => by
      rw [hτ]
      exact hAdjoinDetIdentity _ ((adjoin (S.detIdentity_2 (y a)) (L : Set Ω)).algebraMap_mem
        ⟨y a i, subset_adjoin k _ ⟨i, rfl⟩⟩)
    have hon : S.subringInProof_3 (⇑τ ∘ y (a + l)) := by
      unfold subringInProof_3
      rw [S.ringHomMemKerEq_4 τ]
      exact (hy.1 _).ge
    have hap : S.eNNRealIdentity^[l] (⇑τ ∘ y (a + l)) = y a := by
      rw [← S.powIdentity_708 τ, hLamIdentity]
      exact funext ha
    have hmem : ∀ i, (⇑τ ∘ y (a + l)) i ∈ O :=
      S.oMembership_50 O hc.1 l hon (by rw [hap]; exact hc.2.1)
    obtain ⟨D', hD'⟩ := S.existsIdeal O hc.1 hmem
    rw [Set.mem_ofPred_eq, ← hfunImpl]
    exact ⟨hon, hap, D', hD', hno τ D' hL ha hD'⟩
  have h1 := hl₀ l hll
  have h2 := Set.ncard_le_ncard hsub hHasFiniteSupportGt
  have h3 : S.d ^ (l * S.n) ≤ {y' | ∃ τ : Ω ≃ₐ[S.detIdentity_2 (y a)] Ω, y' = τ ∘ y (a + l)}.ncard := by
    rw [← S.subringEqPow_3 hS l (hy.1 a)]
    exact Set.ncard_le_ncard hSLeUniv hDetIdentityEqBy
  rw [hUnivEqBy] at h3
  rw [hrel, ← hIdealIdentity_19] at intermediateFieldInProof_132
  have h4 := Nat.mul_le_mul_left N h2
  exact absurd (lt_of_le_of_lt (h3.trans (intermediateFieldInProof_132.trans h4)) h1) (lt_irrefl _)
omit hS in
theorem comapIffValuation_36 {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L)
    (x y : K) :
    (O.comap f).valuation x ≤ (O.comap f).valuation y ↔ O.valuation (f x) ≤ O.valuation (f y) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨f a, ValuationSubring.mem_comap.1 a.2⟩, by simp⟩
  · rintro ⟨a, ha⟩
    by_cases hy : y = 0
    · subst hy
      refine ⟨0, ?_⟩
      have : f x = 0 := by simpa using ha.symm
      simp [(map_eq_zero f).1 this]
    · have hfy : f y ≠ 0 := (map_ne_zero f).2 hy
      refine ⟨⟨x / y, ValuationSubring.mem_comap.2 ?_⟩, ?_⟩
      · rw [map_div₀, ← ha, mul_div_assoc, div_self hfy, mul_one]
        exact a.2
      · simp [div_mul_cancel₀ _ hy]

omit hS in
theorem comapIffValuation_38 {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L)
    (x : K) : (O.comap f).valuation x < 1 ↔ O.valuation (f x) < 1 := by
  have h := comapIffValuation_36 O f 1 x
  simp only [map_one] at h
  rw [← not_le, ← not_le, h]

omit hS in
theorem comapIffValuation_39 {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L)
    (x y : K) :
    (O.comap f).valuation x = (O.comap f).valuation y ↔ O.valuation (f x) = O.valuation (f y) := by
  rw [le_antisymm_iff, le_antisymm_iff, comapIffValuation_36, comapIffValuation_36]

omit hS in
theorem aevalMemO_13 {ι : Type} (O : ValuationSubring Ω) (hO : Over k O) {z : ι → Ω}
    (hz : ∀ i, z i ∈ O) (P : MvPolynomial ι k) : aeval z P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hz i)

omit hS in
theorem pushInProof_12 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : OverValuationCondition O y D) :
    OverValuationCondition O (S.eNNRealIdentity y) (S.push D) := by
  refine ⟨h.1, fun i => aevalMemO_13 O h.1 h.2.1 _, fun P => ?_⟩
  rw [TwoLeIdealMvPolynomialTrdegData.push, Ideal.mem_comap, h.2.2]
  simp only [MvPolynomial.aeval_bind₁]
  rfl

omit hS in
theorem pushInProof_11 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : OverValuationCondition O y D)
    (j : ℕ) : OverValuationCondition O (S.eNNRealIdentity^[j] y) (S.push^[j] D) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact S.pushInProof_12 ih

omit hS in
theorem dIdentity_15 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D D' : Ideal (MvPolynomial ι k)} (h : OverValuationCondition O y D) (h' : OverValuationCondition O y D') : D = D' :=
  Ideal.ext fun P => (h.2.2 P).trans (h'.2.2 P).symm

omit hS in
theorem isPrimeInProof_21 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D : Ideal (MvPolynomial ι k)} (h : OverValuationCondition O y D) : D.IsPrime := by
  refine ⟨fun htop => ?_, fun {P Q} hPQ => ?_⟩
  · have h1 : (1 : MvPolynomial ι k) ∈ D := by rw [htop]; trivial
    have := (h.2.2 1).1 h1
    simp at this
  · rw [h.2.2, map_mul, map_mul] at hPQ
    rw [h.2.2, h.2.2]
    have hP := (O.valuation_le_one_iff _).2 (aevalMemO_13 O h.1 h.2.1 P)
    have hQ := (O.valuation_le_one_iff _).2 (aevalMemO_13 O h.1 h.2.1 Q)
    by_contra hc
    push Not at hc
    have h1 : O.valuation (aeval y P) = 1 := le_antisymm hP hc.1
    have h2 : O.valuation (aeval y Q) = 1 := le_antisymm hQ hc.2
    rw [h1, h2, one_mul] at hPQ
    exact lt_irrefl _ hPQ

omit hS in
theorem existsIdealMvPolynomial_3 {ι : Type} (O : ValuationSubring Ω) (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) : ∃ D : Ideal (MvPolynomial ι k), OverValuationCondition O y D := by
  let D : Ideal (MvPolynomial ι k) :=
    { carrier := {P | O.valuation (aeval y P) < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at *
        exact Valuation.map_add_lt _ ha hb
      zero_mem' := by simp
      smul_mem' := fun c P hP => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at *
        calc _ ≤ O.valuation (aeval y P) :=
              mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (aevalMemO_13 O hO hy c))
          _ < 1 := hP }
  exact ⟨D, hO, hy, fun P => Iff.rfl⟩

omit hS in
theorem powIdentity_647 {y : ℤ → S.ι → Ω} (h : S.GeneralPositionIdealCondition y) (c : ℤ) (j : ℕ) :
    S.eNNRealIdentity^[j] (y (c + j)) = y c := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    rw [Function.iterate_succ_apply, ← add_assoc, h.2, ih]

omit hS in
theorem toNatIdentity_7 {y : ℤ → S.ι → Ω} (h : S.GeneralPositionIdealCondition y) {c b : ℤ} (hcb : c ≤ b) :
    S.eNNRealIdentity^[(b - c).toNat] (y b) = y c := by
  have := S.powIdentity_647 h c (b - c).toNat
  have e : c + ((b - c).toNat : ℤ) = b := by omega
  rwa [e] at this

omit hS in
theorem oMembership_39 {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω} (h : S.subringInProof_3 y)
    (hy : ∀ i, S.eNNRealIdentity y i ∈ O) (i : S.ι) : y i ∈ O := by
  refine (ValuationHeightToolkit.D.isIntegralIffMonic _ (y i)).1 (S.isIntegralAdjoin_6 h i) O ?_
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hy j
  | algebraMap r => exact hO r
  | add x z _ _ hx hz => exact add_mem hx hz
  | mul x z _ _ hx hz => exact mul_mem hx hz

omit hS in
theorem addMemO_3 {O : ValuationSubring Ω} (hO : Over k O) {y : ℤ → S.ι → Ω} (h : S.GeneralPositionIdealCondition y)
    (c : ℤ) (hc : ∀ i, y c i ∈ O) (j : ℕ) (i : S.ι) : y (c + j) i ∈ O := by
  induction j generalizing i with
  | zero => simpa using hc i
  | succ j ih =>
    have e : c + ((j + 1 : ℕ) : ℤ) = c + j + 1 := by push_cast; ring
    rw [e]
    refine S.oMembership_39 hO (h.1 _).ge ?_ i
    rw [h.2]
    exact ih

omit hS in
theorem pushBound_4 {D : Ideal S.R} (hD : D.IsPrime) (hI : S.I ≤ D) (j : ℕ) :
    (S.push^[j] D).IsPrime ∧ S.I ≤ S.push^[j] D := by
  induction j with
  | zero => exact ⟨hD, hI⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have := ih.1
    exact ⟨show (Ideal.comap (bind₁ S.F) (S.push^[j] D)).IsPrime from Ideal.IsPrime.comap _,
      fun P hP => show P ∈ Ideal.comap (bind₁ S.F) (S.push^[j] D) from
        Ideal.mem_comap.2 (ih.2 (S.maps P hP))⟩

omit hS in
theorem pushIff_4 {D : Ideal S.R} (hD : D.IsPrime) (hI : S.I ≤ D) (j : ℕ) :
    S.IsPrimeTrdegCondition (S.push^[j] D) ↔ S.IsPrimeTrdegCondition D := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', S.pushIff_2 (S.pushBound_4 hD hI j).1
      (S.pushBound_4 hD hI j).2, ih]

theorem pushIff_7 {D : Ideal S.R} (hD : S.IsPrimeTrdegCondition D) (j : ℕ) : S.PushLamCondition (S.push^[j] D) ↔ S.PushLamCondition D := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', S.pushIff_9 hS ((S.pushIff_4 hD.1 hD.2.1 j).2 hD), ih]

omit hS in
theorem iterateAddApply_3 {C : Set (Ideal S.R)} {D₁ D₂ : Ideal S.R} (h : S.LeadInlCarrier C D₁) (j : ℕ)
    (he : S.push^[j] D₂ = D₁) : S.LeadInlCarrier C D₂ := by
  intro m c hc hm
  apply h (j + m) c hc
  rw [Function.iterate_add_apply, hm, he]

omit hS in
theorem detIdentityBound_25 {y : S.ι → Ω} : S.detIdentity_2 (S.eNNRealIdentity y) ≤ S.detIdentity_2 y := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i, rfl⟩
  refine IntermediateField.algebra_adjoin_le_adjoin k (Set.range y) ?_
  rw [← MvPolynomial.aeval_range]
  exact AlgHom.mem_range_self _ _

omit hS in
theorem detIdentityBound_20 {y : S.ι → Ω} (j : ℕ) : S.detIdentity_2 (S.eNNRealIdentity^[j] y) ≤ S.detIdentity_2 y := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [Function.iterate_succ_apply']; exact S.detIdentityBound_25.trans ih

omit hS in
theorem xIdentity_141 {ι : Type} {z : ι → Ω} (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ i, τ (z i) = z i) :
    ∀ x ∈ IntermediateField.adjoin k (Set.range z), τ x = x := by
  intro x hx
  have := IntermediateField.adjoin_algHom_ext k (s := Set.range z)
    (φ₁ := (τ : Ω →ₐ[k] Ω).comp (IntermediateField.val _)) (φ₂ := IntermediateField.val _)
    (by rintro _ ⟨i, rfl⟩; simp [hτ])
  simpa using DFunLike.congr_fun this ⟨x, hx⟩

omit hS in
theorem comapIff_3 {ι : Type} (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (z : ι → Ω)
    (D : Ideal (MvPolynomial ι k)) : OverValuationCondition (O.comap (τ : Ω →+* Ω)) z D ↔ OverValuationCondition O (τ ∘ z) D := by
  have e : ∀ P : MvPolynomial ι k, (τ : Ω →+* Ω) (aeval z P) = aeval (τ ∘ z) P := fun P => by
    rw [RingHom.coe_coe, Function.comp_def]
    exact DFunLike.congr_fun (MvPolynomial.comp_aeval (f := z) (τ : Ω →ₐ[k] Ω)) P
  unfold OverValuationCondition Over
  simp only [ValuationSubring.mem_comap, comapIffValuation_38, e]
  simp

omit hS in
theorem comapIdentity_33 {O : ValuationSubring Ω} (hO : Over k O) {z : S.ι → Ω} (hz : S.GeneralPositionImpl z)
    {D : Ideal S.R} (hD : S.IsPrimeTrdegCondition D) (hc : OverValuationCondition O z D) :
    ∃ v : PlaceImpl k (S.detIdentity_2 z), O.comap (algebraMap (S.detIdentity_2 z) Ω) = valuationSubringInProof_12 v := by
  let t : S.ι → S.detIdentity_2 z := fun i => ⟨z i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have htop : IntermediateField.adjoin k (Set.range t) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    have hx : (x : Ω) ∈ (IntermediateField.adjoin k (Set.range t)).map (S.detIdentity_2 z).val := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      exact x.2
    obtain ⟨w, hw, hwx⟩ := hx
    have : w = x := Subtype.ext hwx
    exact this ▸ hw
  have : FiniteDimensional (IntermediateField.adjoin k (Set.range t)) (S.detIdentity_2 z) := by
    refine ⟨⟨{1}, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k (Set.range t) := htop ▸ IntermediateField.mem_top
    have : x = (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range t)) • (1 : S.detIdentity_2 z) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hct : OverValuationCondition (O.comap (algebraMap (S.detIdentity_2 z) Ω)) t D := by
    refine ⟨fun r => ?_, fun i => ?_, fun P => ?_⟩
    · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hO r
    · rw [ValuationSubring.mem_comap]; exact hc.2.1 i
    · rw [comapIffValuation_38, hc.2.2]
      have : algebraMap (S.detIdentity_2 z) Ω (aeval t P) = aeval z P :=
        DFunLike.congr_fun (MvPolynomial.comp_aeval (f := t) (S.detIdentity_2 z).val) P
      rw [this]
  have htrImpl : Algebra.trdeg k (S.R ⧸ D) + 1 = Algebra.trdeg k (S.detIdentity_2 z) :=
    hD.2.2.trans ((S.gEqZero hz.ge).1 hz).symm
  obtain ⟨v, hvImpl, -⟩ := ValuationHeightToolkit.valuationSubringIdentity_8 t _ D hct htrImpl
  exact ⟨v, hvImpl.symm⟩

theorem ValuationSubringMvPolynomial.detIdentityIntermediateField [IsAlgClosed Ω] {y y' : ℤ → S.ι → Ω} (h : S.ValuationSubringMvPolynomial y y') (b : ℤ) (O : ValuationSubring Ω) {D}
    (hD : S.IsPrimeTrdegCondition D) (hc : OverValuationCondition O (y b) D) (hf : S.LeadInlCarrier (S.push '' {c | S.IsPrimeTrdegCondition c ∧ S.LocGeneralPositionCondition c}) D) :
    ValuationCondition_18 O (S.detIdentity_2 (y b) ⊔ S.detIdentity_2 (y' b) : IntermediateField k Ω) (S.detIdentity_2 (y b)) := by
  classical
  obtain ⟨a, ha⟩ := h.meet
  obtain ⟨C₀, hC₀, hex⟩ := h.exact
  have hCc : (S.push '' {c | S.IsPrimeTrdegCondition c ∧ S.LocGeneralPositionCondition c}).Finite := (S.hcritAppIdentity hS).image _
  have hC₁ : (C₀ ∪ S.push '' {c | S.IsPrimeTrdegCondition c ∧ S.LocGeneralPositionCondition c}).Finite := hC₀.union hCc
  have hO : Over k O := hc.1
  have he : ¬ S.PushLamCondition D := S.notPushIffPush hS hD hf
  have hcb : min a b ≤ b := min_le_right _ _
  have hca : min a b ≤ a := min_le_left _ _
  have hyc : y (min a b) = y' (min a b) := by
    rw [← S.toNatIdentity_7 h.trdegInProof hca, ← S.toNatIdentity_7 h.trdegInProof_2 hca, ha]
  have uniformPoints_2 : S.eNNRealIdentity^[(b - min a b).toNat] (y b) = y (min a b) := S.toNatIdentity_7 h.trdegInProof hcb
  have hMinIdentity_3 : S.eNNRealIdentity^[(b - min a b).toNat] (y' b) = y (min a b) := by
    rw [hyc]; exact S.toNatIdentity_7 h.trdegInProof_2 hcb
  have hcc : OverValuationCondition O (y (min a b)) (S.push^[(b - min a b).toNat] D) := by
    have := S.pushInProof_11 hc (b - min a b).toNat
    rwa [uniformPoints_2] at this
  have hByIdentity_24 : ∀ i, y' b i ∈ O := by
    intro i
    have := S.addMemO_3 hO h.trdegInProof_2 (min a b) (hyc ▸ hcc.2.1) (b - min a b).toNat i
    have e : min a b + ((b - min a b).toNat : ℤ) = b := by omega
    rwa [e] at this
  obtain ⟨D₂, hPowBound_75⟩ := existsIdealMvPolynomial_3 O hO hByIdentity_24
  have hIsPrimeIdentity_3 := isPrimeInProof_21 hPowBound_75
  have hPushIdentity_4 : S.push^[(b - min a b).toNat] D₂ = S.push^[(b - min a b).toNat] D := by
    have := S.pushInProof_11 hPowBound_75 (b - min a b).toNat
    rw [hMinIdentity_3] at this
    exact dIdentity_15 this hcc
  have hMinimalPeriod_11 : S.I ≤ D₂ := fun P hP => (hPowBound_75.2.2 P).2 (by
    have : aeval (y' b) P = 0 := RingHom.mem_ker.1 ((h.trdegInProof_2.1 b).ge hP)
    simp [this])
  have hPushIffIdentity : S.IsPrimeTrdegCondition D₂ := (S.pushIff_4 hIsPrimeIdentity_3 hMinimalPeriod_11 _).1
    (hPushIdentity_4 ▸ (S.pushIff_4 hD.1 hD.2.1 _).2 hD)
  have he₂ : ¬ S.PushLamCondition D₂ := by
    intro hx
    apply he
    rw [← S.pushIff_7 hS hD (b - min a b).toNat, ← hPushIdentity_4, S.pushIff_7 hS hPushIffIdentity]
    exact hx
  obtain ⟨b₁, hb₁⟩ := S.qEqZero hS h.trdegInProof b O hD hc he (Finset.univ.image (y' b)) _ hC₁
  obtain ⟨τ₁, D₁, hMaxLeMaxLeft_8, hMaxLeMaxLeft_5, hMaxLeMaxLeft_4, hMaxLeMaxLeft_3⟩ := hb₁ (max b₁ b) (le_max_left _ _)
  have hMinimalPeriod_5 : ∀ i, τ₁ (y' b i) = y' b i := fun i =>
    hMaxLeMaxLeft_8 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hComapEqBy_2 : OverValuationCondition (O.comap (τ₁ : Ω →+* Ω)) (y b) D := by
    rw [comapIff_3, show (τ₁ ∘ y b) = y b from funext hMaxLeMaxLeft_5]; exact hc
  have hComapEqBy_4 : OverValuationCondition (O.comap (τ₁ : Ω →+* Ω)) (y' b) D₂ := by
    rw [comapIff_3, show (τ₁ ∘ y' b) = y' b from funext hMinimalPeriod_5]; exact hPowBound_75
  have hComapEqComapIff : OverValuationCondition (O.comap (τ₁ : Ω →+* Ω)) (y (max b₁ b)) D₁ := (comapIff_3 _ _ _ _).2 hMaxLeMaxLeft_4
  obtain ⟨b₂, hb₂⟩ := S.qEqZero hS h.trdegInProof_2 b (O.comap (τ₁ : Ω →+* Ω)) hPushIffIdentity hComapEqBy_4 he₂
    (Finset.univ.image (y (max b₁ b)) ∪ Finset.univ.image (y b)) _ hC₁
  obtain ⟨τ₂, D₃, hMaxLeMaxLeft_6, hMaxLeMaxLeft_2, hMaxLeMaxLeft_7, hMaxLeMaxLeft⟩ := hb₂ (max b₂ (max b₁ b)) (le_max_left _ _)
  have hMaxIdentity_57 : ∀ i, τ₂ (y (max b₁ b) i) = y (max b₁ b) i := fun i =>
    hMaxLeMaxLeft_6 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hMinimalPeriod_13 : ∀ i, τ₂ (y b i) = y b i := fun i =>
    hMaxLeMaxLeft_6 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hComapIdentity_9 : OverValuationCondition ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (y' (max b₂ (max b₁ b))) D₃ :=
    (comapIff_3 _ _ _ _).2 hMaxLeMaxLeft_7
  have hComapEqBy_5 : OverValuationCondition ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (y (max b₁ b)) D₁ := by
    rw [comapIff_3, show (τ₂ ∘ y (max b₁ b)) = y (max b₁ b) from funext hMaxIdentity_57]; exact hComapEqComapIff
  have hComapEqBy : OverValuationCondition ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (y b) D := by
    rw [comapIff_3, show (τ₂ ∘ y b) = y b from funext hMinimalPeriod_13]; exact hComapEqBy_2
  have hle₁ : max b₁ b ≤ max b₂ (max b₁ b) := le_max_right _ _
  have hle : b ≤ max b₂ (max b₁ b) := (le_max_right _ _).trans hle₁
  have hmem : ∀ i, y (max b₂ (max b₁ b)) i ∈ (O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω) := by
    intro i
    have := S.addMemO_3 hComapEqBy.1 h.trdegInProof (max b₁ b) hComapEqBy_5.2.1
      (max b₂ (max b₁ b) - max b₁ b).toNat i
    have e : max b₁ b + ((max b₂ (max b₁ b) - max b₁ b).toNat : ℤ) = max b₂ (max b₁ b) := by omega
    rwa [e] at this
  obtain ⟨D₄, hComputable_16⟩ := existsIdealMvPolynomial_3 _ hComapEqBy.1 hmem
  have hPushIdentity_3 : S.push^[(max b₂ (max b₁ b) - max b₁ b).toNat] D₄ = D₁ := by
    have := S.pushInProof_11 hComputable_16 (max b₂ (max b₁ b) - max b₁ b).toNat
    rw [S.toNatIdentity_7 h.trdegInProof hle₁] at this
    exact dIdentity_15 this hComapEqBy_5
  have hPushIdentity_5 : S.push^[(max b₂ (max b₁ b) - b).toNat] D₄ = D := by
    have := S.pushInProof_11 hComputable_16 (max b₂ (max b₁ b) - b).toNat
    rw [S.toNatIdentity_7 h.trdegInProof hle] at this
    exact dIdentity_15 this hComapEqBy
  have hMinimalPeriod_7 : S.I ≤ D₄ := fun P hP => (hComputable_16.2.2 P).2 (by
    have : aeval (y (max b₂ (max b₁ b))) P = 0 := RingHom.mem_ker.1 ((h.trdegInProof.1 _).ge hP)
    simp [this])
  have hMinimalPeriod_6 : S.IsPrimeTrdegCondition D₄ :=
    (S.pushIff_4 (isPrimeInProof_21 hComputable_16) hMinimalPeriod_7 _).1 (hPushIdentity_5 ▸ hD)
  have hMinimalPeriod_9 := S.iterateAddApply_3 hMaxLeMaxLeft_3 _ hPushIdentity_3
  have hx := (hex (max b₂ (max b₁ b)) _ D₄ D₃ hMinimalPeriod_6 hComputable_16 hComapIdentity_9
    (fun j c hc => hMinimalPeriod_9 j c (Set.mem_union_left _ hc))
    (fun j c hc => hMaxLeMaxLeft j c (Set.mem_union_left _ hc))).1
  have hvImpl := S.detIdentity_75 hS (l := (max b₂ (max b₁ b) - b).toNat) (h.trdegInProof.1 _) hD
    (by rw [S.toNatIdentity_7 h.trdegInProof hle]; exact hComapEqBy) hf
  rw [S.toNatIdentity_7 h.trdegInProof hle] at hvImpl
  have hB₂ : ValuationCondition_18 ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (S.detIdentity_2 (y' b))
      (S.detIdentity_2 (y b)) := by
    intro x hx'
    have hx'' : x ∈ S.detIdentity_2 (y' (max b₂ (max b₁ b))) := by
      have := S.detIdentityBound_20 (y := y' (max b₂ (max b₁ b))) (max b₂ (max b₁ b) - b).toNat
      rw [S.toNatIdentity_7 h.trdegInProof_2 hle] at this
      exact this hx'
    obtain ⟨x₁, hx₁, e₁⟩ := hx x hx''
    obtain ⟨x₂, hx₂, e₂⟩ := hvImpl x₁ hx₁
    exact ⟨x₂, hx₂, e₁.trans e₂⟩
  have hB : ValuationCondition_18 O (S.detIdentity_2 (y' b)) (S.detIdentity_2 (y b)) := by
    intro x hx'
    obtain ⟨x₂, hx₂, e⟩ := hB₂ x hx'
    refine ⟨x₂, hx₂, ?_⟩
    rw [comapIffValuation_39, comapIffValuation_39] at e
    have f1 := xIdentity_141 τ₂ hMaxLeMaxLeft_2 x hx'
    have f2 := xIdentity_141 τ₂ hMinimalPeriod_13 x₂ hx₂
    have f3Impl := xIdentity_141 τ₁ hMinimalPeriod_5 x hx'
    have f4 := xIdentity_141 τ₁ hMaxLeMaxLeft_5 x₂ hx₂
    simp only [RingHom.coe_coe] at e
    rwa [f1, f2, f3Impl, f4] at e
  obtain ⟨M, hM, hG, hp, hw⟩ := S.detIdentityLeM hS (b - min a b).toNat (z := y (min a b)) (h.trdegInProof.1 _).ge
  have h₁ : S.detIdentity_2 (y (min a b)) ≤ S.detIdentity_2 (y b) := by
    have := S.detIdentityBound_20 (y := y b) (b - min a b).toNat
    rwa [uniformPoints_2] at this
  have h₂ : S.detIdentity_2 (y (min a b)) ≤ S.detIdentity_2 (y' b) := by
    have := S.detIdentityBound_20 (y := y' b) (b - min a b).toNat
    rwa [hMinIdentity_3] at this
  have h₁' : S.detIdentity_2 (y b) ≤ M := hw _ (h.trdegInProof.1 b).ge uniformPoints_2
  have h₂' : S.detIdentity_2 (y' b) ≤ M := hw _ (h.trdegInProof_2.1 b).ge hMinIdentity_3
  obtain ⟨v, hvImpl⟩ : ∃ v : PlaceImpl k (S.detIdentity_2 (y (min a b))),
      O.comap (algebraMap (S.detIdentity_2 (y (min a b))) Ω) = valuationSubringInProof_12 v :=
    comapIdentity_33 S hO (h.trdegInProof.1 _) ((S.pushIff_4 hD.1 hD.2.1 _).2 hD) hcc
  have := hG
  exact valuationConditionIntermediate_2 O hO (S.detIdentity_2 (y (min a b))) (S.detIdentity_2 (y b)) (S.detIdentity_2 (y' b)) M h₁ h₂ h₁' h₂' hp v hvImpl hB
omit hS in
theorem aevalMemO_29 {ι : Type} {z : ι → Ω} {O : ValuationSubring Ω} (hO : Over k O)
    (hz : ∀ i, z i ∈ O) (P : MvPolynomial ι k) : aeval z P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact hO c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz i)

omit hS in
theorem eIdentity_34 {ι : Type} {z : ι → Ω} {O : ValuationSubring Ω}
    {E E' : Ideal (MvPolynomial ι k)} (h : OverValuationCondition O z E) (h' : OverValuationCondition O z E') : E = E' :=
  Ideal.ext fun P => (h.2.2 P).trans (h'.2.2 P).symm

omit hS in
theorem pushInProof_18 {z : S.ι → Ω} {O : ValuationSubring Ω} {E : Ideal S.R} (h : OverValuationCondition O z E) :
    OverValuationCondition O (S.eNNRealIdentity z) (S.push E) := by
  refine ⟨h.1, fun i => aevalMemO_29 h.1 h.2.1 (S.F i), fun P => ?_⟩
  show P ∈ E.comap (bind₁ S.F) ↔ _
  rw [Ideal.mem_comap, h.2.2, MvPolynomial.aeval_bind₁]
  rfl

omit hS in
theorem isPrimeLeE {z : S.ι → Ω} {O : ValuationSubring Ω} {E : Ideal S.R} (hz : S.GeneralPositionImpl z)
    (h : OverValuationCondition O z E) : E.IsPrime ∧ S.I ≤ E := by
  have hz' : colLeSpan k z = S.I := hz
  refine ⟨⟨fun hE => ?_, fun {P Q} hPQ => ?_⟩, fun P hP => ?_⟩
  · have h1 : (1 : S.R) ∈ E := by rw [hE]; exact Submodule.mem_top
    have := (h.2.2 1).1 h1
    simp at this
  · rw [h.2.2, map_mul, map_mul] at hPQ
    rw [h.2.2, h.2.2]
    have hP := (O.valuation_le_one_iff _).2 (aevalMemO_29 h.1 h.2.1 P)
    have hQ := (O.valuation_le_one_iff _).2 (aevalMemO_29 h.1 h.2.1 Q)
    by_contra hn
    push_neg at hn
    rw [le_antisymm hP hn.1, le_antisymm hQ hn.2, one_mul] at hPQ
    exact lt_irrefl _ hPQ
  · have hP' : P ∈ colLeSpan k z := by rw [hz']; exact hP
    have h0 : aeval z P = 0 := RingHom.mem_ker.1 hP'
    rw [h.2.2, h0, map_zero]
    exact zero_lt_one

omit hS in
theorem powEqSub_7 {y : ℤ → S.ι → Ω} (hy : S.GeneralPositionIdealCondition y) (j : ℕ) (b : ℤ) :
    S.eNNRealIdentity^[j] (y b) = y (b - j) := by
  induction j generalizing b with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    have := hy.2 (b - ((j + 1 : ℕ) : ℤ))
    rwa [show b - ((j + 1 : ℕ) : ℤ) + 1 = b - j by push_cast; ring] at this

omit hS in
theorem toNatHyEq {y y' : ℤ → S.ι → Ω} (hy : S.GeneralPositionIdealCondition y) (hy' : S.GeneralPositionIdealCondition y') {a : ℤ}
    (ha : y a = y' a) {c : ℤ} (hc : c ≤ a) : y c = y' c := by
  have h1 := S.powEqSub_7 hy (a - c).toNat a
  have h2 := S.powEqSub_7 hy' (a - c).toNat a
  have e : a - ((a - c).toNat : ℤ) = c := by omega
  rw [ha, h2, e] at h1
  exact h1.symm

omit hS in
theorem pushIff_8 {y : ℤ → S.ι → Ω} (hy : S.GeneralPositionIdealCondition y) {O : ValuationSubring Ω} (j : ℕ) :
    ∀ (b : ℤ) (E : Ideal S.R), OverValuationCondition O (y b) E →
      OverValuationCondition O (y (b - j)) (S.push^[j] E) ∧ (S.IsPrimeTrdegCondition (S.push^[j] E) ↔ S.IsPrimeTrdegCondition E) := by
  induction j with
  | zero => intro b E h; simpa using h
  | succ j ih =>
    intro b E h
    have hb : S.eNNRealIdentity (y b) = y (b - 1) := by
      have := hy.2 (b - 1)
      rwa [sub_add_cancel] at this
    have h1 : OverValuationCondition O (y (b - 1)) (S.push E) := by rw [← hb]; exact S.pushInProof_18 h
    obtain ⟨h2, h3⟩ := ih (b - 1) (S.push E) h1
    have hp := S.isPrimeLeE (hy.1 b) h
    rw [Function.iterate_succ_apply]
    refine ⟨?_, h3.trans (S.pushIff_2 hp.1 hp.2)⟩
    rwa [show b - ((j + 1 : ℕ) : ℤ) = b - 1 - j by push_cast; ring]

theorem ValuationSubringMvPolynomial.symm {y y' : ℤ → S.ι → Ω} (h : S.ValuationSubringMvPolynomial y y') : S.ValuationSubringMvPolynomial y' y := by
  obtain ⟨a, ha⟩ := h.meet
  obtain ⟨C, hC, hx⟩ := h.exact
  refine ⟨h.trdegInProof_2, h.trdegInProof, ⟨a, ha.symm⟩, ⟨C, hC, ?_⟩⟩
  intro b O D D' hD hc hc' hf hf'
  have hD' : S.IsPrimeTrdegCondition D' := by
    obtain ⟨c1, d1⟩ := S.pushIff_8 h.trdegInProof_2 (b - a).toNat b D hc
    obtain ⟨c2, d2⟩ := S.pushIff_8 h.trdegInProof (b - a).toNat b D' hc'
    have he : y (b - ((b - a).toNat : ℤ)) = y' (b - ((b - a).toNat : ℤ)) :=
      S.toNatHyEq h.trdegInProof h.trdegInProof_2 ha (by omega)
    rw [he] at c2
    rw [← d2, eIdentity_34 c2 c1, d1]
    exact hD
  exact (hx b O D' D hD' hc' hc hf' hf).symm
omit [IsAlgClosed k] hS in
theorem aevalMemO_8 {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

omit [IsAlgClosed k] hS in
theorem existsIdealMvPolynomial_4 {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) : ∃ D : Ideal (MvPolynomial ι k), OverValuationCondition O y D := by
  refine ⟨{ carrier := {P | O.valuation (aeval y P) < 1}
            add_mem' := fun {a b} ha hb => ?_
            zero_mem' := by simp
            smul_mem' := fun c P hP => ?_ }, hO, hy, fun P => Iff.rfl⟩
  · change O.valuation (aeval y a) < 1 at ha
    change O.valuation (aeval y b) < 1 at hb
    show O.valuation (aeval y (a + b)) < 1
    rw [map_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)
  · change O.valuation (aeval y P) < 1 at hP
    show O.valuation (aeval y (c • P)) < 1
    rw [smul_eq_mul, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2
      (aevalMemO_8 hO hy c))) hP

omit [IsAlgClosed k] hS in
theorem isPrimeInProof_17 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D : Ideal (MvPolynomial ι k)} (h : OverValuationCondition O y D) : D.IsPrime := by
  obtain ⟨hO, hy, hD⟩ := h
  have hle : ∀ P, O.valuation (aeval y P) ≤ 1 := fun P =>
    (O.valuation_le_one_iff _).2 (aevalMemO_8 hO hy P)
  refine ⟨fun htop => ?_, fun {P Q} hPQ => ?_⟩
  · have h1 : (1 : MvPolynomial ι k) ∈ D := by rw [htop]; exact Submodule.mem_top
    have := (hD 1).1 h1
    simp at this
  · rw [hD, hD]
    rw [hD, map_mul, map_mul] at hPQ
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    have h1 := le_antisymm (hle P) hc.1
    have h2 := le_antisymm (hle Q) hc.2
    rw [h1, h2, one_mul] at hPQ
    exact lt_irrefl _ hPQ

omit [IsAlgClosed k] hS in
theorem dIdentity_19 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D D' : Ideal (MvPolynomial ι k)} (h : OverValuationCondition O y D) (h' : OverValuationCondition O y D') : D = D' := by
  ext P
  rw [h.2.2, h'.2.2]

omit [IsAlgClosed k] hS in
theorem dBound_11 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : OverValuationCondition O y D)
    (hy : S.subringInProof_3 y) : S.I ≤ D := by
  intro P hP
  have h0 : aeval y P = 0 := RingHom.mem_ker.1 (hy hP)
  rw [h.2.2, h0]
  simp

omit [IsAlgClosed k] hS in
theorem pushInProof_17 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : OverValuationCondition O y D)
    (l : ℕ) : OverValuationCondition O (S.eNNRealIdentity^[l] y) (S.push^[l] D) := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    obtain ⟨hO, hy, hD⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨hO, fun i => aevalMemO_8 hO hy (S.F i), fun P => ?_⟩
    rw [TwoLeIdealMvPolynomialTrdegData.push, Ideal.mem_comap, hD, aeval_bind₁]
    rfl

omit [IsAlgClosed k] hS in
theorem powIdentity_515 {y : ℤ → S.ι → Ω} (hy : S.GeneralPositionIdealCondition y) (c : ℤ) (j : ℕ) :
    S.eNNRealIdentity^[j] (y (c + j)) = y c := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, show c + ((j + 1 : ℕ) : ℤ) = c + j + 1 by push_cast; ring,
      hy.2]
    exact ih

omit [IsAlgClosed k] hS in
theorem toNatPowIdentityEq {y y' : ℤ → S.ι → Ω} (hy : S.GeneralPositionIdealCondition y) (hy' : S.GeneralPositionIdealCondition y') {a : ℤ}
    (h : y a = y' a) {m : ℤ} (hm : m ≤ a) : y m = y' m := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, a = m + j := ⟨(a - m).toNat, by omega⟩
  rw [← powIdentity_515 S hy m j, ← powIdentity_515 S hy' m j, h]

omit [IsAlgClosed k] hS in
theorem detIdentityBound_23 (y : S.ι → Ω) (l : ℕ) : S.detIdentity_2 (S.eNNRealIdentity^[l] y) ≤ S.detIdentity_2 y := by
  induction l generalizing y with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans (ih _) ?_
    rw [TwoLeIdealMvPolynomialTrdegData.detIdentity_2, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    refine IntermediateField.algebra_adjoin_le_adjoin k _ ?_
    rw [← MvPolynomial.aeval_range]
    exact (AlgHom.mem_range _).2 ⟨S.F i, rfl⟩

omit [IsAlgClosed k] hS in
theorem xIdentity_165 {τ : Ω ≃ₐ[k] Ω} {y : S.ι → Ω} (h : ∀ i, τ (y i) = y i) {x : Ω}
    (hx : x ∈ S.detIdentity_2 y) : τ x = x := by
  unfold TwoLeIdealMvPolynomialTrdegData.detIdentity_2 at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | algebraMap c => exact τ.commutes c
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | inv a _ ha => rw [map_inv₀, ha]
  | mul a b _ _ ha hb => rw [map_mul, ha, hb]

omit [IsAlgClosed k] hS in
theorem comapIffValuation_24 (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (x z : Ω) :
    (O.comap (τ : Ω →+* Ω)).valuation x ≤ (O.comap (τ : Ω →+* Ω)).valuation z ↔
      O.valuation (τ x) ≤ O.valuation (τ z) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨τ a, ValuationSubring.mem_comap.1 a.2⟩, by rw [← ha, map_mul]⟩
  · rintro ⟨a, ha⟩
    refine ⟨⟨τ.symm a, ValuationSubring.mem_comap.2 (by simp)⟩, τ.injective ?_⟩
    rw [map_mul, AlgEquiv.apply_symm_apply, ha]

omit [IsAlgClosed k] hS in
theorem comapIffValuation_40 (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (x z : Ω) :
    (O.comap (τ : Ω →+* Ω)).valuation x = (O.comap (τ : Ω →+* Ω)).valuation z ↔
      O.valuation (τ x) = O.valuation (τ z) := by
  rw [le_antisymm_iff, le_antisymm_iff, comapIffValuation_24, comapIffValuation_24]

omit [IsAlgClosed k] hS in
theorem comapIffValuation_25 (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (x : Ω) :
    (O.comap (τ : Ω →+* Ω)).valuation x < 1 ↔ O.valuation (τ x) < 1 := by
  have := comapIffValuation_24 O τ 1 x
  simp only [map_one] at this
  rw [← not_le, ← not_le, this]

omit [IsAlgClosed k] hS in
theorem comapInProof_7 {ι : Type} {O : ValuationSubring Ω} {τ : Ω ≃ₐ[k] Ω} {z : ι → Ω}
    {E : Ideal (MvPolynomial ι k)} (h : OverValuationCondition O (τ ∘ z) E) :
    OverValuationCondition (O.comap (τ : Ω →+* Ω)) z E := by
  obtain ⟨hO, hz, hE⟩ := h
  have key : ∀ P : MvPolynomial ι k, aeval (τ ∘ z) P = τ (aeval z P) := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  refine ⟨fun c => ValuationSubring.mem_comap.2 ?_, fun i => ValuationSubring.mem_comap.2 ?_,
    fun P => ?_⟩
  · simpa using hO c
  · simpa using hz i
  · rw [hE, key, comapIffValuation_25]

omit hS in
theorem addMemO_2 {y : ℤ → S.ι → Ω} (hy : S.GeneralPositionIdealCondition y) {O : ValuationSubring Ω} (hO : Over k O)
    {c : ℤ} (hc : ∀ i, y c i ∈ O) (j : ℕ) : ∀ i, y (c + j) i ∈ O := by
  induction j with
  | zero => simpa using hc
  | succ j ih =>
    intro i
    have hon : S.subringInProof_3 (y (c + (j + 1 : ℕ))) := (hy.1 _).ge
    have happ : S.eNNRealIdentity (y (c + (j + 1 : ℕ))) = y (c + j) := by
      rw [show c + ((j + 1 : ℕ) : ℤ) = c + j + 1 by push_cast; ring]
      exact hy.2 _
    have hint := S.isIntegralAdjoin_6 hon i
    have hle : ∀ b ∈ Algebra.adjoin k (Set.range (S.eNNRealIdentity (y (c + (j + 1 : ℕ))))), b ∈ O := by
      intro b hb
      rw [← MvPolynomial.aeval_range] at hb
      obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hb
      exact aevalMemO_8 hO (by rw [happ]; exact ih) P
    let φ : Algebra.adjoin k (Set.range (S.eNNRealIdentity (y (c + (j + 1 : ℕ))))) →+* O :=
      { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    have h2 := IsIntegral.map_of_comp_eq φ (RingHom.id Ω) (RingHom.ext fun _ => rfl) hint
    obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
    have hx' : (x : Ω) = y (c + ((j + 1 : ℕ) : ℤ)) i := hx
    rw [← hx']
    exact x.2

omit hS in
theorem succPush {y : ℤ → S.ι → Ω} (hy : S.GeneralPositionIdealCondition y) {O : ValuationSubring Ω} (c : ℤ) (j : ℕ)
    {E : Ideal S.R} (hE : OverValuationCondition O (y (c + j)) E) (hD : S.IsPrimeTrdegCondition (S.push^[j] E)) : S.IsPrimeTrdegCondition E := by
  induction j generalizing E with
  | zero => simpa using hD
  | succ j ih =>
    have h1 : OverValuationCondition O (y (c + j)) (S.push E) := by
      have := pushInProof_17 S hE 1
      simp only [Function.iterate_one] at this
      rwa [show c + ((j + 1 : ℕ) : ℤ) = c + j + 1 by push_cast; ring, hy.2] at this
    rw [Function.iterate_succ_apply] at hD
    exact (S.pushIff_2 (isPrimeInProof_17 hE) (dBound_11 S hE (hy.1 _).ge)).1 (ih h1 hD)

omit [IsAlgClosed k] hS in
theorem iterateAddApply_2 {C : Set (Ideal S.R)} {E : Ideal S.R} (l : ℕ) (h : S.LeadInlCarrier C (S.push^[l] E)) :
    S.LeadInlCarrier C E := by
  intro j c hc he
  apply h (l + j) c hc
  rw [Function.iterate_add_apply, he]

theorem pushInProof_21 {D : Ideal S.R} (hD : S.IsPrimeTrdegCondition D) (he : ¬ S.PushLamCondition D) (j : ℕ) :
    S.IsPrimeTrdegCondition (S.push^[j] D) ∧ ¬ S.PushLamCondition (S.push^[j] D) := by
  induction j with
  | zero => simpa using ⟨hD, he⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(S.pushIff_2 ih.1.1 ih.1.2.1).2 ih.1, ?_⟩
    rw [S.pushIff_9 hS ih.1]
    exact ih.2

omit [IsAlgClosed k] hS in
theorem valuationCondition_83 {O : ValuationSubring Ω} {A B C : Set Ω} (h1 : ValuationCondition_18 O A B)
    (h2 : ValuationCondition_18 O B C) : ValuationCondition_18 O A C := by
  intro x hx
  obtain ⟨b, hb, e⟩ := h1 x hx
  obtain ⟨c, hc, e'⟩ := h2 b hb
  exact ⟨c, hc, e.trans e'⟩

omit [IsAlgClosed k] hS in
theorem hcInProof_3 {O : ValuationSubring Ω} {τ : Ω ≃ₐ[k] Ω} {A A' B B' : Set Ω} (hA : A ⊆ A')
    (h1 : ValuationCondition_18 (O.comap (τ : Ω →+* Ω)) A' B') (h2 : ValuationCondition_18 (O.comap (τ : Ω →+* Ω)) B' B)
    (hfA : ∀ x ∈ A, τ x = x) (hfB : ∀ x ∈ B, τ x = x) : ValuationCondition_18 O A B := by
  intro x hx
  obtain ⟨c, hc, e⟩ := h1 x (hA hx)
  obtain ⟨c', hc', e'⟩ := h2 c hc
  refine ⟨c', hc', ?_⟩
  have := (comapIffValuation_40 O τ x c').1 (e.trans e')
  rwa [hfA x hx, hfB c' hc'] at this

theorem ValuationSubringMvPolynomial.trans [IsAlgClosed Ω] {y y' y'' : ℤ → S.ι → Ω} (h : S.ValuationSubringMvPolynomial y y') (h' : S.ValuationSubringMvPolynomial y' y'') :
    S.ValuationSubringMvPolynomial y y'' := by
  classical
  obtain ⟨hy, hy', ⟨a, ha⟩, C, hC, hE⟩ := h
  obtain ⟨-, hBaseChangeEqAdd, ⟨a', ha'⟩, C', hC', hEImpl⟩ := h'
  have hKf : (S.push '' {c | S.IsPrimeTrdegCondition c ∧ S.LocGeneralPositionCondition c}).Finite := (S.hcritAppIdentity hS).image _
  refine ⟨hy, hBaseChangeEqAdd, ⟨min a a', ?_⟩, C ∪ C' ∪ S.push '' {c | S.IsPrimeTrdegCondition c ∧ S.LocGeneralPositionCondition c},
    (hC.union hC').union hKf, ?_⟩
  · rw [toNatPowIdentityEq S hy hy' ha (min_le_left _ _), toNatPowIdentityEq S hy' hBaseChangeEqAdd ha' (min_le_right _ _)]
  intro b O D D'' hD hc hcImpl hf hf''
  have hfr : ∀ {E : Ideal S.R}, S.LeadInlCarrier (C ∪ C' ∪ S.push '' {c | S.IsPrimeTrdegCondition c ∧ S.LocGeneralPositionCondition c}) E →
      S.LeadInlCarrier (C ∪ C') E ∧ S.LeadInlCarrier (S.push '' {c | S.IsPrimeTrdegCondition c ∧ S.LocGeneralPositionCondition c}) E :=
    fun hE => ⟨fun j c hc => hE j c (Or.inl hc), fun j c hc => hE j c (Or.inr hc)⟩
  obtain ⟨m, charZeroSubEqZero, hDistEqBy_6, hmb⟩ : ∃ m, m ≤ a ∧ m ≤ a' ∧ m ≤ b :=
    ⟨min (min a a') b, by omega, by omega, by omega⟩
  have hm : y m = y' m := toNatPowIdentityEq S hy hy' ha charZeroSubEqZero
  obtain ⟨j0Impl, rfl⟩ : ∃ j : ℕ, b = m + j := ⟨(b - m).toNat, by omega⟩
  have hcmImpl : OverValuationCondition O (y m) (S.push^[j0Impl] D) := by
    have := pushInProof_17 S hc j0Impl
    rwa [powIdentity_515 S hy] at this
  obtain ⟨hMaxBound_2, hXm⟩ := pushInProof_21 S hS hD (S.notPushIffPush hS hD (hfr hf).2) j0Impl
  have hMultisetIdentity : OverValuationCondition O (y' m) (S.push^[j0Impl] D) := by rw [← hm]; exact hcmImpl
  let L : Finset Ω := Finset.univ.image (y (m + j0Impl)) ∪ Finset.univ.image (y'' (m + j0Impl))
  obtain ⟨b₀, hb₀⟩ := S.qEqZero hS hy' m O hMaxBound_2 hMultisetIdentity hXm L (C ∪ C') (hC.union hC')
  obtain ⟨l, hl⟩ : ∃ l : ℕ, max b₀ (m + j0Impl) = m + j0Impl + l :=
    ⟨(max b₀ (m + j0Impl) - (m + j0Impl)).toNat, by omega⟩
  obtain ⟨τ, E', hL, hInrIdentity_2, hMinimalPeriod_17, hFinrankEqRelfinrank⟩ := hb₀ (m + j0Impl + l) (by omega)
  have hfix : ∀ i, τ (y (m + j0Impl) i) = y (m + j0Impl) i := fun i => hL _ (by simp [L])
  have hYIdentity_10 : ∀ i, τ (y'' (m + j0Impl) i) = y'' (m + j0Impl) i := fun i => hL _ (by simp [L])
  have hO1 : Over k (O.comap (τ : Ω →+* Ω)) := fun c =>
    ValuationSubring.mem_comap.2 (by simpa using hc.1 c)
  have hinImpl : ∀ i, y (m + j0Impl) i ∈ O.comap (τ : Ω →+* Ω) := fun i =>
    ValuationSubring.mem_comap.2 (by simpa [hfix i] using hc.2.1 i)
  have hYIdentity_4 : ∀ i, y'' (m + j0Impl) i ∈ O.comap (τ : Ω →+* Ω) := fun i =>
    ValuationSubring.mem_comap.2 (by simpa [hYIdentity_10 i] using hcImpl.2.1 i)
  obtain ⟨E, hMulLeJ⟩ := existsIdealMvPolynomial_4 hO1 (addMemO_2 S hy hO1 hinImpl l)
  obtain ⟨E'', hEInProof_29⟩ := existsIdealMvPolynomial_4 hO1 (addMemO_2 S hBaseChangeEqAdd hO1 hYIdentity_4 l)
  have hComapIdentity_11 : OverValuationCondition (O.comap (τ : Ω →+* Ω)) (y' (m + j0Impl + l)) E' := comapInProof_7 hMinimalPeriod_17
  have hComapIdentity : OverValuationCondition (O.comap (τ : Ω →+* Ω)) (y (m + j0Impl)) D :=
    comapInProof_7 (by rwa [show (τ ∘ y (m + j0Impl)) = y (m + j0Impl) from funext hfix])
  have hComapIdentity_10 : OverValuationCondition (O.comap (τ : Ω →+* Ω)) (y'' (m + j0Impl)) D'' :=
    comapInProof_7 (by rwa [show (τ ∘ y'' (m + j0Impl)) = y'' (m + j0Impl) from funext hYIdentity_10])
  have hComapIdentity_3 : OverValuationCondition (O.comap (τ : Ω →+* Ω)) (y' m) (S.push^[j0Impl] D) :=
    comapInProof_7 (by rwa [show (τ ∘ y' m) = y' m from funext hInrIdentity_2])
  have hFinrankEqBy : S.push^[l] E = D := by
    have := pushInProof_17 S hMulLeJ l
    rw [powIdentity_515 S hy] at this
    exact dIdentity_19 this hComapIdentity
  have hPushEqD : S.push^[l] E'' = D'' := by
    have := pushInProof_17 S hEInProof_29 l
    rw [powIdentity_515 S hBaseChangeEqAdd] at this
    exact dIdentity_19 this hComapIdentity_10
  have hlev : m + j0Impl + l = m + ((j0Impl + l : ℕ) : ℤ) := by push_cast; ring
  have hComapEqBy_3 : OverValuationCondition (O.comap (τ : Ω →+* Ω)) (y' (m + ((j0Impl + l : ℕ) : ℤ))) E' := by
    rw [← hlev]; exact hComapIdentity_11
  have hPushIdentity : S.push^[j0Impl + l] E' = S.push^[j0Impl] D := by
    have := pushInProof_17 S hComapEqBy_3 (j0Impl + l)
    rw [powIdentity_515 S hy'] at this
    exact dIdentity_19 this hComapIdentity_3
  have hDE : S.IsPrimeTrdegCondition E := succPush S hy (m + j0Impl) l hMulLeJ (by rw [hFinrankEqBy]; exact hD)
  have hSuccPushIdentity : S.IsPrimeTrdegCondition E' := succPush S hy' m (j0Impl + l) hComapEqBy_3 (by rw [hPushIdentity]; exact hMaxBound_2)
  have hfE := hfr (iterateAddApply_2 S l (by rw [hFinrankEqBy]; exact hf))
  have hHfIdentity_4 := hfr (iterateAddApply_2 S l (by rw [hPushEqD]; exact hf''))
  obtain ⟨e1, e2⟩ := hE (m + j0Impl + l) _ E E' hDE hMulLeJ hComapIdentity_11
    (fun j c hc => hfE.1 j c (Or.inl hc)) (fun j c hc => hFinrankEqRelfinrank j c (Or.inl hc))
  obtain ⟨e3Impl, e4⟩ := hEImpl (m + j0Impl + l) _ E' E'' hSuccPushIdentity hComapIdentity_11 hEInProof_29
    (fun j c hc => hFinrankEqRelfinrank j c (Or.inr hc)) (fun j c hc => hHfIdentity_4.1 j c (Or.inr hc))
  have hd := S.detIdentity_75 hS (l := l) (hy.1 (m + j0Impl + l)) hD
    (by rw [powIdentity_515 S hy]; exact hComapIdentity) (hfr hf).2
  have hm' : y' m = y'' m := toNatPowIdentityEq S hy' hBaseChangeEqAdd ha' hDistEqBy_6
  have hPushIdentity_7 : S.push^[j0Impl] D'' = S.push^[j0Impl] D := by
    have := pushInProof_17 S hcImpl j0Impl
    rw [powIdentity_515 S hBaseChangeEqAdd, ← hm', ← hm] at this
    exact dIdentity_19 this hcmImpl
  have hD'' : S.IsPrimeTrdegCondition D'' := succPush S hBaseChangeEqAdd m j0Impl hcImpl (by rw [hPushIdentity_7]; exact hMaxBound_2)
  have hMulDvdMulIffLeftIdentity := S.detIdentity_75 hS (l := l) (hBaseChangeEqAdd.1 (m + j0Impl + l)) hD''
    (by rw [powIdentity_515 S hBaseChangeEqAdd]; exact hComapIdentity_10) (hfr hf'').2
  rw [powIdentity_515 S hy] at hd
  rw [powIdentity_515 S hBaseChangeEqAdd] at hMulDvdMulIffLeftIdentity
  refine ⟨hcInProof_3 (fun x hx => ?_) (valuationCondition_83 e3Impl e1) hd
      (fun x hx => xIdentity_165 S hYIdentity_10 hx) (fun x hx => xIdentity_165 S hfix hx),
    hcInProof_3 (fun x hx => ?_) (valuationCondition_83 e2 e4) hMulDvdMulIffLeftIdentity
      (fun x hx => xIdentity_165 S hfix hx) (fun x hx => xIdentity_165 S hYIdentity_10 hx)⟩
  · have h1 := detIdentityBound_23 S (y'' (m + j0Impl + l)) l
    rw [powIdentity_515 S hBaseChangeEqAdd] at h1
    exact h1 hx
  · have h1 := detIdentityBound_23 S (y (m + j0Impl + l)) l
    rw [powIdentity_515 S hy] at h1
    exact h1 hx
omit [IsAlgClosed k] hS in
theorem aevalIff_53 {L L' J : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : colLeSpan k u = colLeSpan k w) (P : MvPolynomial J k) :
    aeval u P = 0 ↔ aeval w P = 0 := by
  have h1 : P ∈ colLeSpan k u ↔ P ∈ colLeSpan k w := by rw [hq]
  simpa [colLeSpan, RingHom.mem_ker] using h1

omit [IsAlgClosed k] hS in
theorem valuationIff_94 {L : Type} [Field L] (V : ValuationSubring L) (a b : L) :
    V.valuation a = V.valuation b ↔ (a = 0 ↔ b = 0) ∧ a / b ∈ V ∧ b / a ∈ V := by
  rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
  · simp
  · constructor
    · intro h; exact absurd h.symm ((Valuation.ne_zero_iff _).2 hb)
    · rintro ⟨h, -⟩; exact absurd (h.1 rfl) hb
  · constructor
    · intro h; exact absurd h ((Valuation.ne_zero_iff _).2 ha)
    · rintro ⟨h, -⟩; exact absurd (h.2 rfl) ha
  · have pa : 0 < V.valuation a := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha)
    have pb : 0 < V.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
    rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_div₀, map_div₀,
      div_le_one₀ pb, div_le_one₀ pa, le_antisymm_iff]
    simp [ha, hb]

omit [IsAlgClosed k] hS in
theorem valuationIff_111 {L : Type} [Field L] (V : ValuationSubring L) (a : L) :
    V.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ V := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have pa : 0 < V.valuation a := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha)
    rw [← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ pa]
    simp [ha]

omit [IsAlgClosed k] hS in
theorem mvPolynomialIffAeval_3 {L L' J : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    (u : J → L') (w : J → L) (hq : colLeSpan k u = colLeSpan k w) (O : ValuationSubring L') :
    ∃ O₁ : ValuationSubring L, ∀ P Q : MvPolynomial J k,
      (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁) := by
  classical
  have : (colLeSpan k u).IsPrime := RingHom.ker_isPrime _
  let isUnitDet_2 : (MvPolynomial J k ⧸ colLeSpan k u) →+* L' :=
    Ideal.Quotient.lift (colLeSpan k u) (aeval u : MvPolynomial J k →ₐ[k] L').toRingHom
      (fun a ha => (RingHom.mem_ker).1 ha)
  let subInProof_6 : (MvPolynomial J k ⧸ colLeSpan k u) →+* L :=
    Ideal.Quotient.lift (colLeSpan k u) (aeval w : MvPolynomial J k →ₐ[k] L).toRingHom
      (fun a ha => (RingHom.mem_ker).1 (show a ∈ colLeSpan k w from hq ▸ ha))
  have hgu : Function.Injective isUnitDet_2 := by
    refine (injective_iff_map_eq_zero isUnitDet_2).2 fun a ha => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((RingHom.mem_ker).2 ha)
  have hEvalEqZero : Function.Injective subInProof_6 := by
    refine (injective_iff_map_eq_zero subInProof_6).2 fun a ha => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hq ▸ (RingHom.mem_ker).2 ha)
  let K := FractionRing (MvPolynomial J k ⧸ colLeSpan k u)
  let primeInProof : K →+* L' := IsFractionRing.lift hgu
  let submoduleInProof_37 : K →+* L := IsFractionRing.lift hEvalEqZero
  have hu : ∀ P : MvPolynomial J k,
      primeInProof (algebraMap _ K (Ideal.Quotient.mk (colLeSpan k u) P)) = aeval u P := fun P => by
    show IsFractionRing.lift hgu _ = _
    rw [IsFractionRing.lift_algebraMap]; rfl
  have hw : ∀ P : MvPolynomial J k,
      submoduleInProof_37 (algebraMap _ K (Ideal.Quotient.mk (colLeSpan k u) P)) = aeval w P := fun P => by
    show IsFractionRing.lift hEvalEqZero _ = _
    rw [IsFractionRing.lift_algebraMap]; rfl
  let R := O.comap primeInProof
  obtain ⟨O₁, withBoundary_2, hloc⟩ := IsLocalRing.exists_factor_valuationRing (submoduleInProof_37.comp (algebraMap R K))
  have key : ∀ x : K, x ∈ R ↔ submoduleInProof_37 x ∈ O₁ := by
    intro x
    refine ⟨fun hx => withBoundary_2 ⟨x, hx⟩, fun hx => ?_⟩
    by_contra hxR
    have hx0 : x ≠ 0 := fun h => hxR (h ▸ R.zero_mem)
    have hi : x⁻¹ ∈ R := (R.mem_or_inv_mem x).resolve_left hxR
    have hunit : IsUnit (⟨x⁻¹, hi⟩ : R) := by
      refine hloc.map_nonunit _ (isUnit_iff_exists_inv.2 ⟨⟨submoduleInProof_37 x, hx⟩, Subtype.ext ?_⟩)
      show submoduleInProof_37 x⁻¹ * submoduleInProof_37 x = 1
      rw [map_inv₀, inv_mul_cancel₀ ((map_ne_zero submoduleInProof_37).2 hx0)]
    obtain ⟨s, hs⟩ := isUnit_iff_exists_inv.1 hunit
    have hs' : x⁻¹ * (s : K) = 1 := congrArg Subtype.val hs
    have hsx : (s : K) = x := by
      calc (s : K) = x * (x⁻¹ * s) := by rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
        _ = x := by rw [hs', mul_one]
    exact hxR (hsx ▸ s.2)
  refine ⟨O₁, fun P Q => ?_⟩
  rw [← hu P, ← hu Q, ← hw P, ← hw Q, ← map_div₀ primeInProof, ← map_div₀ submoduleInProof_37, ← key]
  exact ValuationSubring.mem_comap.symm

omit [IsAlgClosed k] hS in
theorem valuationIff_68 {L L' J : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : colLeSpan k u = colLeSpan k w) {O : ValuationSubring L'}
    {O₁ : ValuationSubring L}
    (T : ∀ P Q : MvPolynomial J k, (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁))
    (P Q P' Q' : MvPolynomial J k) :
    O.valuation (aeval u P / aeval u Q) = O.valuation (aeval u P' / aeval u Q') ↔
      O₁.valuation (aeval w P / aeval w Q) = O₁.valuation (aeval w P' / aeval w Q') := by
  have hZImpl := aevalIff_53 hq
  have e1 := T (P * Q') (Q * P')
  have e2 := T (P' * Q) (Q' * P)
  simp only [map_mul] at e1 e2
  rw [valuationIff_94, valuationIff_94]
  simp only [div_div_div_eq]
  rw [e1, e2, div_eq_zero_iff, div_eq_zero_iff, div_eq_zero_iff, div_eq_zero_iff, hZImpl, hZImpl, hZImpl, hZImpl]

omit [IsAlgClosed k] hS in
theorem aevalIffMvPolynomial {L L' J σ : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : colLeSpan k u = colLeSpan k w) {O : ValuationSubring L'}
    {O₁ : ValuationSubring L}
    (T : ∀ P Q : MvPolynomial J k, (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁))
    (f : σ → J) (D : Ideal (MvPolynomial σ k)) (hc : OverValuationCondition O (u ∘ f) D) : OverValuationCondition O₁ (w ∘ f) D := by
  have hZImpl := aevalIff_53 hq
  have hle : ∀ P : MvPolynomial J k, aeval u P ∈ O ↔ aeval w P ∈ O₁ := fun P => by simpa using T P 1
  have hlt : ∀ P : MvPolynomial J k,
      O.valuation (aeval u P) < 1 ↔ O₁.valuation (aeval w P) < 1 := fun P => by
    have h1 : (aeval u P)⁻¹ ∈ O ↔ (aeval w P)⁻¹ ∈ O₁ := by simpa using T 1 P
    rw [valuationIff_111, valuationIff_111, hZImpl P, h1]
  unfold OverValuationCondition Over at hc ⊢
  refine ⟨fun a => ?_, fun i => ?_, fun P => ?_⟩
  · simpa using (hle (C a)).1 (by simpa using hc.1 a)
  · simpa using (hle (X (f i))).1 (by simpa using hc.2.1 i)
  · rw [hc.2.2 P, ← aeval_rename, ← aeval_rename]
    exact hlt _

omit [IsAlgClosed k] hS in
theorem adjoinRange_19 {L L' J σ τ : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : colLeSpan k u = colLeSpan k w) {O : ValuationSubring L'}
    {O₁ : ValuationSubring L}
    (T : ∀ P Q : MvPolynomial J k, (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁))
    (f : σ → J) (g : τ → J)
    (h : ValuationCondition_18 O₁ (adjoin k (Set.range (w ∘ f)) : IntermediateField k L)
      (adjoin k (Set.range (w ∘ g)) : IntermediateField k L)) :
    ValuationCondition_18 O (adjoin k (Set.range (u ∘ f)) : IntermediateField k L')
      (adjoin k (Set.range (u ∘ g)) : IntermediateField k L') := by
  intro a ha
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff k _ a).1 ha
  obtain ⟨b, hb, hvImpl⟩ := h (aeval w (rename f P) / aeval w (rename f Q))
    ((IntermediateField.mem_adjoin_range_iff k _ _).2 ⟨P, Q, by simp [aeval_rename]⟩)
  obtain ⟨P', Q', rfl⟩ := (IntermediateField.mem_adjoin_range_iff k _ b).1 hb
  refine ⟨aeval (u ∘ g) P' / aeval (u ∘ g) Q',
    (IntermediateField.mem_adjoin_range_iff k _ _).2 ⟨P', Q', rfl⟩, ?_⟩
  have := (valuationIff_68 hq T (rename f P) (rename f Q) (rename g P') (rename g Q')).2
    (by simpa [aeval_rename] using hvImpl)
  simpa [aeval_rename] using this

theorem ValuationSubringMvPolynomial.hzMeet {Ω' : Type} [Field Ω'] [Algebra k Ω'] {y y' : ℤ → S.ι → Ω} {z z' : ℤ → S.ι → Ω'} (h : S.ValuationSubringMvPolynomial y y')
    (hz : S.GeneralPositionIdealCondition z) (hz' : S.GeneralPositionIdealCondition z') (c : ℤ)
    (hi : ∀ b, colLeSpan k (Sum.elim (z b) (z' b)) = colLeSpan k (Sum.elim (y (b + c)) (y' (b + c)))) : S.ValuationSubringMvPolynomial z z' := by
  obtain ⟨C, hC, hE⟩ := h.exact
  refine ⟨hz, hz', ?_, C, hC, ?_⟩
  · obtain ⟨a, ha⟩ := h.meet
    refine ⟨a - c, funext fun i => ?_⟩
    have hmem : (X (Sum.inl i) - X (Sum.inr i) : MvPolynomial (S.ι ⊕ S.ι) k) ∈
        colLeSpan k (Sum.elim (z (a - c)) (z' (a - c))) := by
      rw [hi, sub_add_cancel]
      simp [colLeSpan, RingHom.mem_ker, ha]
    simpa [colLeSpan, RingHom.mem_ker, sub_eq_zero] using hmem
  · intro b O D D' hD hc hc' hf hf'
    obtain ⟨O₁, T⟩ := mvPolynomialIffAeval_3 (Sum.elim (z b) (z' b))
      (Sum.elim (y (b + c)) (y' (b + c))) (hi b) O
    have h₁ := aevalIffMvPolynomial (hi b) T Sum.inl D hc
    have h₂ := aevalIffMvPolynomial (hi b) T Sum.inr D' hc'
    obtain ⟨e₁, e₂⟩ := hE (b + c) O₁ D D' hD h₁ h₂ hf hf'
    exact ⟨adjoinRange_19 (hi b) T Sum.inr Sum.inl e₁, adjoinRange_19 (hi b) T Sum.inl Sum.inr e₂⟩

end
end ValuationHeightToolkit.TwoLeIdealMvPolynomialTrdegData

namespace ValuationHeightToolkit.EvenAevalIdentityValuationData
variable {k : Type} [Field k] [IsAlgClosed k] (S : EvenAevalIdentityValuationData k) {D : Ideal S.R}
theorem mvPolynomialBind {σ : Type} {d : ℕ} (F : σ → MvPolynomial σ k)
    (hF : ∀ i, (F i).IsHomogeneous d) {P : MvPolynomial σ k} {m : ℕ} (hP : P.IsHomogeneous m) :
    (MvPolynomial.bind₁ F P).IsHomogeneous (d * m) :=
  hP.eval₂ (algebraMap k (MvPolynomial σ k)) F
    (fun r => by rw [MvPolynomial.algebraMap_eq]; exact MvPolynomial.isHomogeneous_C _ r) hF

theorem mvPolynomialIdentity_676 {σ : Type} {d : ℕ} (hd : 0 < d) (F : σ → MvPolynomial σ k)
    (hF : ∀ i, (F i).IsHomogeneous d) (P : MvPolynomial σ k) (m : ℕ) :
    MvPolynomial.homogeneousComponent (d * m) (MvPolynomial.bind₁ F P) =
      MvPolynomial.bind₁ F (MvPolynomial.homogeneousComponent m P) := by
  classical
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
  simp only [map_sum]
  have h : ∀ i ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.homogeneousComponent (d * m)
          (MvPolynomial.bind₁ F (MvPolynomial.homogeneousComponent i P)) =
        if m = i then MvPolynomial.bind₁ F (MvPolynomial.homogeneousComponent i P) else 0 := by
    intro i _
    rw [MvPolynomial.homogeneousComponent_of_mem ((MvPolynomial.mem_homogeneousSubmodule _ _).2
      (mvPolynomialBind F hF (MvPolynomial.homogeneousComponent_isHomogeneous i P)))]
    by_cases hmi : m = i
    · simp [hmi]
    · have hNeInProof : d * m ≠ d * i := fun h => hmi (Nat.eq_of_mul_eq_mul_left hd h)
      simp [hmi, hNeInProof]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    rw [Finset.mem_range, not_lt] at hm
    omega

theorem pMemE {σ : Type} (A : Ideal (MvPolynomial σ k)) (hA : A.IsPrime) :
    ∃ E : Ideal (MvPolynomial σ k), E.IsPrime ∧ E ≤ A ∧ Hom E ∧
      ∀ (P : MvPolynomial σ k) (m : ℕ), P.IsHomogeneous m → P ∈ A → P ∈ E := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := σ) (R := k)
  refine ⟨(A.homogeneousCore (MvPolynomial.homogeneousSubmodule σ k)).toIdeal,
    hA.homogeneousCore, A.toIdeal_homogeneousCore_le _, ?_, ?_⟩
  · intro P hP m
    have h1 := (A.homogeneousCore (MvPolynomial.homogeneousSubmodule σ k)).isHomogeneous m hP
    have h2 : (DirectSum.decompose (MvPolynomial.homogeneousSubmodule σ k) P m :
        MvPolynomial σ k) = MvPolynomial.homogeneousComponent m P :=
      MvPolynomial.decomposition.decompose'_apply P m
    rwa [h2] at h1
  · intro P m hP absoluteValueInProof_13
    exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem
      ⟨m, (MvPolynomial.mem_homogeneousSubmodule _ _).2 hP⟩ absoluteValueInProof_13

theorem sumMemRange_13 (P : S.R) : ∃ (N : ℕ) (a : ℕ → S.R),
    P ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a j) * P ^ j ∈ S.I := by
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.toTwoLeIdealMvPolynomialTrdegData.appIdentity_2
  have hdiscInProof_2 : S.subringInProof_3 y := hy.ge
  have hint := S.toTwoLeIdealMvPolynomialTrdegData.isIntegralAdjoin_6 hdiscInProof_2
  have hx : IsIntegral (Algebra.adjoin k (Set.range (S.eNNRealIdentity y))) (MvPolynomial.aeval y P) := by
    have hle : Algebra.adjoin k (Set.range y) ≤
        (integralClosure (Algebra.adjoin k (Set.range (S.eNNRealIdentity y))) Ω).restrictScalars k :=
      Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hint i)
    have hmem : MvPolynomial.aeval y P ∈ Algebra.adjoin k (Set.range y) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨P, rfl⟩
    exact hle hmem
  obtain ⟨p, hpmImpl, hp⟩ := hx
  have hc : ∀ j, ∃ a : S.R,
      MvPolynomial.aeval y (MvPolynomial.bind₁ S.F a) = ((p.coeff j : _) : Ω) := by
    intro j
    have hj : ((p.coeff j : _) : Ω) ∈ (MvPolynomial.aeval (R := k) (S.eNNRealIdentity y)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff j).2
    obtain ⟨a, ha⟩ := hj
    exact ⟨a, by rw [MvPolynomial.aeval_bind₁]; exact ha⟩
  choose a ha using hc
  refine ⟨p.natDegree, a, ?_⟩
  rw [← hy]
  show _ ∈ RingHom.ker _
  rw [RingHom.mem_ker]
  simp only [map_add, map_sum, map_mul, map_pow, ha]
  rw [hpmImpl.as_sum] at hp
  simpa [Polynomial.eval₂_finsetSum] using hp

theorem dLeE {E : Ideal S.R} (hE : E.IsPrime) (hI : S.I ≤ E) (hWittVectorGt : E ≤ D)
    (hc : ∀ P, MvPolynomial.bind₁ S.F P ∈ D → MvPolynomial.bind₁ S.F P ∈ E) : D ≤ E := by
  intro x hx
  by_contra hxE
  obtain ⟨N, a, hN⟩ := sumMemRange_13 S x
  have key : ∀ (N : ℕ) (a : ℕ → S.R),
      x ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a j) * x ^ j ∈ E → False := by
    intro N
    induction N with
    | zero =>
      intro a h
      simp only [pow_zero, Finset.range_zero, Finset.sum_empty, add_zero] at h
      exact hE.ne_top ((Ideal.eq_top_iff_one _).2 h)
    | succ N ih =>
      intro a h
      have hsplit : x ^ (N + 1) + ∑ j ∈ Finset.range (N + 1),
          MvPolynomial.bind₁ S.F (a j) * x ^ j =
          x * (x ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ j) +
            MvPolynomial.bind₁ S.F (a 0) := by
        rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
        have e : ∀ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ (j + 1) =
            x * (MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ j) := fun j _ => by ring
        rw [Finset.sum_congr rfl e]
        ring
      rw [hsplit] at h
      have hMvPolynomialEqBy_9 : MvPolynomial.bind₁ S.F (a 0) ∈ D := by
        have h1 := D.sub_mem (hWittVectorGt h) (D.mul_mem_right
          (x ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ j) hx)
        simpa using h1
      have h1 := E.sub_mem h (hc _ hMvPolynomialEqBy_9)
      simp only [add_sub_cancel_right] at h1
      rcases hE.mem_or_mem h1 with h2 | h2
      · exact hxE h2
      · exact ih (fun j => a (j + 1)) h2
  exact key N a (hI hN)

theorem pushIff_10 (h : D.IsPrime) (h' : S.I ≤ D) : Hom (S.push D) ↔ Hom D := by
  have hd : 0 < S.d := by have := S.two_le; omega
  constructor
  · intro hQ
    obtain ⟨E, hE, hWittVectorGt, hHEmem, hEmem⟩ := pMemE D h
    have hsum : ∀ P : S.R, (∀ m, MvPolynomial.homogeneousComponent m P ∈ E) → P ∈ E :=
      fun P hP => by
        rw [← MvPolynomial.sum_homogeneousComponent P]
        exact E.sum_mem fun m _ => hP m
    have hIE : S.I ≤ E := fun P hP => hsum P fun m =>
      hEmem _ m (MvPolynomial.homogeneousComponent_isHomogeneous m P) (h' (S.hom P hP m))
    have hc : ∀ P, MvPolynomial.bind₁ S.F P ∈ D → MvPolynomial.bind₁ S.F P ∈ E := by
      intro P hP
      have hPQ : P ∈ S.push D := hP
      rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
      exact E.sum_mem fun m _ => hEmem _ (S.d * m)
        (mvPolynomialBind S.F S.isHomogeneousInProof (MvPolynomial.homogeneousComponent_isHomogeneous m P))
        (hQ P hPQ m)
    have hDE := dLeE S hE hIE hWittVectorGt hc
    intro P hP m
    exact hWittVectorGt (hHEmem P (hDE hP) m)
  · intro hD P hP m
    show MvPolynomial.bind₁ S.F (MvPolynomial.homogeneousComponent m P) ∈ D
    rw [← mvPolynomialIdentity_676 hd S.F S.isHomogeneousInProof]
    exact hD _ hP _
theorem trdegStrictBound_5 {κ A : Type} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A]
    [Algebra.FiniteType κ A] (P : Ideal A) [P.IsPrime] (hP : P ≠ ⊥) :
    Algebra.trdeg κ (A ⧸ P) < Algebra.trdeg κ A := by
  classical
  have hft : Algebra.FiniteType κ (A ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ κ P) (Ideal.Quotient.mkₐ_surjective κ P)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ (A ⧸ P)
  have hfin : Algebra.trdeg κ (A ⧸ P) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have hcard : Cardinal.mk s = Algebra.trdeg κ (A ⧸ P) := by
    simpa using hs.lift_cardinalMk_eq_trdeg
  have hsfin : s.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hcard ▸ hfin)
  have : Finite s := hsfin.to_subtype
  have hx : ∀ a : s, ∃ b : A, Ideal.Quotient.mk P b = a := fun a => Ideal.Quotient.mk_surjective _
  choose x hx using hx
  have hcomp : (Ideal.Quotient.mkₐ κ P) ∘ x = ((↑) : s → A ⧸ P) := funext fun a => hx a
  have hind : AlgebraicIndependent κ x :=
    AlgebraicIndependent.of_comp (Ideal.Quotient.mkₐ κ P) (by rw [hcomp]; exact hs.1)
  by_contra hle
  rw [not_lt] at hle
  have hb : IsTranscendenceBasis κ x :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (hle.trans hcard.ge)
  have := hb.isAlgebraic
  obtain ⟨p, hpP, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  have hNeInProof : P.under (Algebra.adjoin κ (Set.range x)) ≠ ⊥ :=
    Ideal.under_ne_bot_of_algebraic_mem hp0 hpP (Algebra.IsAlgebraic.isAlgebraic p)
  obtain ⟨b, hBNotMemRoots, hb0Impl⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeInProof
  have hMem_21 : (b : A) ∈ (MvPolynomial.aeval (R := κ) x).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact b.2
  obtain ⟨f, hf⟩ := hMem_21
  change MvPolynomial.aeval x f = (b : A) at hf
  have hmkImpl : MvPolynomial.aeval ((Ideal.Quotient.mkₐ κ P) ∘ x) f = 0 := by
    rw [show ((Ideal.Quotient.mkₐ κ P) ∘ x) = fun i => Ideal.Quotient.mkₐ κ P (x i) from rfl,
      ← MvPolynomial.comp_aeval_apply, hf]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hBNotMemRoots
  rw [hcomp] at hmkImpl
  have rEqZero : f = 0 := hs.1 (by rw [hmkImpl, map_zero])
  apply hb0Impl
  apply Subtype.ext
  simp [← hf, rEqZero]

theorem trdegStrictBound {κ σ : Type} [Field κ] [Finite σ] {P Q : Ideal (MvPolynomial σ κ)}
    [P.IsPrime] [Q.IsPrime] (h : P < Q) :
    Algebra.trdeg κ (MvPolynomial σ κ ⧸ Q) < Algebra.trdeg κ (MvPolynomial σ κ ⧸ P) := by
  classical
  have hft : Algebra.FiniteType κ (MvPolynomial σ κ ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ κ P) (Ideal.Quotient.mkₐ_surjective κ P)
  have hprime : (Q.map (Ideal.Quotient.mkₐ κ P)).IsPrime :=
    Ideal.map_isPrime_of_surjective (Ideal.Quotient.mkₐ_surjective κ P)
      (by show RingHom.ker (Ideal.Quotient.mk P) ≤ Q; rw [Ideal.mk_ker]; exact h.le)
  obtain ⟨q, hqQ, hqPImpl⟩ := SetLike.exists_of_lt h
  have hbot : Q.map (Ideal.Quotient.mkₐ κ P) ≠ ⊥ := by
    intro hq
    have : Ideal.Quotient.mkₐ κ P q ∈ Q.map (Ideal.Quotient.mkₐ κ P) := Ideal.mem_map_of_mem _ hqQ
    rw [hq, Ideal.mem_bot, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at this
    exact hqPImpl this
  have := trdegStrictBound_5 (κ := κ) (Q.map (Ideal.Quotient.mkₐ κ P)) hbot
  rwa [(DoubleQuot.quotQuotEquivQuotOfLEₐ κ h.le).trdeg_eq] at this


theorem mvPolynomialGradedAlgebra_2 (h : S.IsPrimeTrdegCondition D) {g : S.R} {m : ℕ} (hg : g.IsHomogeneous m) (hI : g ∉ S.I) (hD : g ∈ D) : Hom D := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := S.ι) (R := k)
  obtain ⟨hAdjoinMembership, hID, hDt⟩ := h
  have hdec : ∀ (r : S.R) (i : ℕ),
      (DirectSum.decompose (MvPolynomial.homogeneousSubmodule S.ι k) r i : S.R) =
        MvPolynomial.homogeneousComponent i r :=
    fun r i => MvPolynomial.decomposition.decompose'_apply r i
  have hCardEqPowMem : S.I.IsHomogeneous (MvPolynomial.homogeneousSubmodule S.ι k) := by
    intro i r hr
    rw [hdec]
    exact S.hom r hr i
  set C := (D.homogeneousCore (MvPolynomial.homogeneousSubmodule S.ι k)).toIdeal with hCdef
  have hAddIdentity_11 : C.IsPrime := hAdjoinMembership.homogeneousCore
  have hfinComp : S.I ≤ C := by
    have := Ideal.homogeneousCore_mono (MvPolynomial.homogeneousSubmodule S.ι k) hID
    rw [← hCardEqPowMem.toIdeal_homogeneousCore_eq_self]
    exact this
  have hMaxEqAdd : g ∈ C :=
    Ideal.mem_homogeneousCore_of_homogeneous_of_mem
      ⟨m, (MvPolynomial.mem_homogeneousSubmodule m g).mpr hg⟩ hD
  have hCD : C ≤ D := Ideal.toIdeal_homogeneousCore_le _ D
  have hCeq : C = D := by
    by_contra hNeInProof
    have hlt1 : C < D := lt_of_le_of_ne hCD hNeInProof
    have hlt2 : S.I < C := lt_of_le_of_ne hfinComp (fun he => hI (he ▸ hMaxEqAdd))
    have := S.prime
    have h1 := trdegStrictBound hlt1
    have h2 := trdegStrictBound hlt2
    obtain ⟨K, _, _, _, z, hz⟩ := ValuationHeightToolkit.D.valuationIdentity_4 (k := k) S.prime
    have hdiscInProof_2 : S.subringInProof_3 z := hz.ge
    have hgen := (S.toTwoLeIdealMvPolynomialTrdegData.gEqZero hdiscInProof_2).mp hz
    rw [ValuationHeightToolkit.D.trdegIdentity, hz] at hgen
    rw [hgen] at h2
    obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.mp (h2.trans Cardinal.natCast_lt_aleph0)
    obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.mp (h1.trans (hb ▸ Cardinal.natCast_lt_aleph0))
    rw [ha, hb] at h1
    rw [hb] at h2
    rw [ha] at hDt
    have e1 : a < b := by exact_mod_cast h1
    have e2 : b < S.n := by exact_mod_cast h2
    have e3Impl : a + 1 = S.n := by exact_mod_cast hDt
    omega
  intro P hP i
  have := ((Ideal.IsHomogeneous.iff_eq _ D).mpr hCeq) i hP
  rwa [hdec] at this
open MvPolynomial in
theorem bindEqPow_3 {K ι : Type} [Field K] (a : K) {Q : MvPolynomial ι K} {m : ℕ}
    (hQ : Q.IsHomogeneous m) : bind₁ (fun i => C a * X i) Q = C (a ^ m) * Q := by
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdegImpl : s.degree = m := by
    have := hQ (mem_support_iff.mp hs)
    rw [Finsupp.degree_eq_weight_one]
    exact this
  rw [bind₁_monomial, monomial_eq, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [← Finsupp.degree_apply, hdegImpl, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    mul_comm (Q.coeff s)]

open MvPolynomial in
theorem bindEqRange {K ι : Type} [Field K] (a : K) (P : MvPolynomial ι K) :
    bind₁ (fun i => C a * X i) P =
      ∑ j ∈ Finset.range (P.totalDegree + 1), C (a ^ j) * homogeneousComponent j P := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    bindEqPow_3 a (homogeneousComponent_isHomogeneous j P)

open MvPolynomial in
theorem bindIdentity_9 {K ι : Type} [Field K] (a b : K) (P : MvPolynomial ι K) :
    bind₁ (fun i => C a * X i) (bind₁ (fun i => C b * X i) P) =
      bind₁ (fun i => C (a * b) * X i) P := by
  rw [bind₁_bind₁]
  refine congrArg (fun f => bind₁ f P) (funext fun i => ?_)
  simp only [map_mul, bind₁_C_right, bind₁_X_right]
  ring

open MvPolynomial in
theorem bindEqP_4 {K ι : Type} [Field K] (P : MvPolynomial ι K) :
    bind₁ (fun i => C (1 : K) * X i) P = P := by
  simp only [map_one, one_mul]
  exact congrArg (fun f : MvPolynomial ι K →ₐ[K] MvPolynomial ι K => f P) bind₁_X_left

open MvPolynomial in
theorem aevalIdentity_824 {K ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (a : K) (y : ι → Ω)
    (P : MvPolynomial ι K) :
    aeval y (bind₁ (fun i => C a * X i) P) = aeval (fun i => algebraMap K Ω a * y i) P := by
  rw [aeval_bind₁]
  refine congrArg (fun f => aeval f P) (funext fun i => ?_)
  simp

omit [IsAlgClosed k] in
open MvPolynomial in
theorem bindMembership_9 (S : EvenAevalIdentityValuationData k) (a : k) {P : S.R} (hP : P ∈ S.I) :
    bind₁ (fun i => C a * X i) P ∈ S.I := by
  rw [bindEqRange]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (S.hom P hP j)

omit [IsAlgClosed k] in
open MvPolynomial in
theorem comapIdentity_29 (S : EvenAevalIdentityValuationData k) {a : k} (ha : a ≠ 0) :
    S.I.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R) = S.I := by
  ext P
  rw [Ideal.mem_comap]
  refine ⟨fun h => ?_, bindMembership_9 S a⟩
  have := bindMembership_9 S a⁻¹ h
  rwa [bindIdentity_9, inv_mul_cancel₀ ha, bindEqP_4] at this

open MvPolynomial in
theorem algebraMapEqComap {K ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (a : K) (y : ι → Ω) :
    colLeSpan K (fun i => algebraMap K Ω a * y i) =
      (colLeSpan K y).comap (bind₁ (fun i => C a * X i) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K) := by
  ext P
  simp only [colLeSpan, RingHom.mem_ker, Ideal.mem_comap, aevalIdentity_824]

omit [IsAlgClosed k] in
theorem subringGtAlgebraMap (S : EvenAevalIdentityValuationData k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k) {w : S.ι → Ω}
    (h : S.subringInProof_3 w) : S.subringInProof_3 (fun i => algebraMap k Ω a * w i) := by
  intro P hP
  show P ∈ colLeSpan k (fun i => algebraMap k Ω a * w i)
  rw [algebraMapEqComap, Ideal.mem_comap]
  exact h (bindMembership_9 S a hP)

omit [IsAlgClosed k] in
open MvPolynomial in
theorem algebraMapIdentity_319 (S : EvenAevalIdentityValuationData k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k) (w : S.ι → Ω) :
    S.eNNRealIdentity (fun i => algebraMap k Ω a * w i) = fun i => algebraMap k Ω (a ^ S.d) * S.eNNRealIdentity w i := by
  funext i
  simp only [TwoLeIdealMvPolynomialTrdegData.eNNRealIdentity]
  rw [← aevalIdentity_824, bindEqPow_3 a (S.isHomogeneousInProof i), map_mul, aeval_C]

omit [IsAlgClosed k] in
theorem algebraMapIdentity_348 (S : EvenAevalIdentityValuationData k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k) (l : ℕ) (w : S.ι → Ω) :
    S.eNNRealIdentity^[l] (fun i => algebraMap k Ω a * w i) =
      fun i => algebraMap k Ω (a ^ (S.d ^ l)) * S.eNNRealIdentity^[l] w i := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, algebraMapIdentity_319, ← pow_mul,
      pow_succ]

omit [IsAlgClosed k] in
theorem algebraMapInclusion (S : EvenAevalIdentityValuationData k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k)
    (O : ValuationSubring Ω) (hO : Over k O) (l : ℕ) (y : S.ι → Ω) :
    (fun w i => algebraMap k Ω a * w i) '' S.isOpenMemTarget O l y ⊆
      S.isOpenMemTarget O l (fun i => algebraMap k Ω a * y i) := by
  rintro _ ⟨w, ⟨hw, happ, hvImpl⟩, rfl⟩
  refine ⟨subringGtAlgebraMap S a hw, ?_, fun i => ?_⟩
  · rw [algebraMapIdentity_348, algebraMapIdentity_348, happ]
  · have hva : O.valuation (algebraMap k Ω a) ≤ 1 := (O.valuation_le_one_iff _).mpr (hO a)
    rw [← mul_sub, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hva) (hvImpl i)

omit [IsAlgClosed k] in
open MvPolynomial in
theorem locInProof_53 (S : EvenAevalIdentityValuationData k) {a : k} (ha : a ≠ 0) {l e : ℕ} {D : Ideal S.R}
    (h : S.Loc l (D.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R)) e) : S.Loc l D e := by
  intro Ω _ _ _ y O hy hc
  have ha' : algebraMap k Ω a ≠ 0 := (map_ne_zero _).mpr ha
  have hy' : S.GeneralPositionImpl (fun i => algebraMap k Ω a * y i) := by
    show colLeSpan k _ = S.I
    rw [algebraMapEqComap, show colLeSpan k y = S.I from hy, comapIdentity_29 S ha]
  have hc' : OverValuationCondition O (fun i => algebraMap k Ω a * y i)
      (D.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R)) :=
    ⟨hc.1, fun i => O.mul_mem _ _ (hc.1 a) (hc.2.1 i), fun P => by
      rw [Ideal.mem_comap, hc.2.2, aevalIdentity_824]⟩
  have hback : (fun i => algebraMap k Ω a⁻¹ * (algebraMap k Ω a * y i)) = y := by
    funext i
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  have hsetImpl : S.isOpenMemTarget O l (fun i => algebraMap k Ω a * y i) =
      (fun w i => algebraMap k Ω a * w i) '' S.isOpenMemTarget O l y := by
    refine Set.Subset.antisymm (fun w' hw' => ?_) (algebraMapInclusion S a O hc.1 l y)
    have := algebraMapInclusion S a⁻¹ O hc.1 l _ ⟨w', hw', rfl⟩
    rw [hback] at this
    refine ⟨_, this, ?_⟩
    funext i
    show algebraMap k Ω a * (algebraMap k Ω a⁻¹ * w' i) = w' i
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
  have hinj : Function.Injective (fun (w : S.ι → Ω) i => algebraMap k Ω a * w i) := by
    intro w w' hww
    funext i
    exact mul_left_cancel₀ ha' (congrFun hww i)
  rw [← h Ω _ O hy' hc', hsetImpl, Set.ncard_image_of_injective _ hinj]

omit [IsAlgClosed k] in
open MvPolynomial in
theorem comapGtMul (S : EvenAevalIdentityValuationData k) {a : k} (ha : a ≠ 0) {D : Ideal S.R} (h : S.IsPrimeTrdegCondition D) :
    S.IsPrimeTrdegCondition (D.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R)) := by
  have := h.1
  set σ : S.R →ₐ[k] S.R := bind₁ (fun i => C a * X i)
  set τ : S.R →ₐ[k] S.R := bind₁ (fun i => C a⁻¹ * X i)
  have hσ : Function.Surjective σ := fun P => ⟨τ P, by
    simp only [σ, τ]; rw [bindIdentity_9, mul_inv_cancel₀ ha, bindEqP_4]⟩
  have hτ : Function.Surjective τ := fun P => ⟨σ P, by
    simp only [σ, τ]; rw [bindIdentity_9, inv_mul_cancel₀ ha, bindEqP_4]⟩
  have hle : D ≤ (D.comap σ).comap τ := fun P hP => by
    simp only [Ideal.mem_comap, σ, τ]
    rwa [bindIdentity_9, mul_inv_cancel₀ ha, bindEqP_4]
  have surj : ∀ {I : Ideal S.R} (J : Ideal S.R) (f : S.R →ₐ[k] S.R) (hf : Function.Surjective f)
      (H : I ≤ J.comap f), Function.Surjective (Ideal.quotientMapₐ J f H) := by
    intro I J f hf H x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, rfl⟩ := hf b
    exact ⟨Ideal.Quotient.mk I c, rfl⟩
  refine ⟨Ideal.comap_isPrime _ _,
    fun P hP => Ideal.mem_comap.mpr (h.2.1 (bindMembership_9 S a hP)), ?_⟩
  rw [← h.2.2]
  congr 1
  exact le_antisymm (trdeg_le_of_surjective _ (surj _ τ hτ hle))
    (trdeg_le_of_surjective _ (surj D σ hσ le_rfl))

theorem actEqX {K β : Type} [Field K] [IsAlgClosed K] (T : Set β) (hT : T.Finite)
    (act : K → β → β) (hmul : ∀ a b x, act a (act b x) = act (a * b) x) (honeImpl : ∀ x, act 1 x = x)
    (x : β) (hx : ∀ a, a ≠ 0 → act a x ∈ T) (a : K) (ha : a ≠ 0) : act a x = x := by
  classical
  set N := hT.toFinset.card
  have mapsToIdentity : ∀ μ : K, μ ≠ 0 → ∀ i j, i < j → j ≤ N → act (μ ^ i) x = act (μ ^ j) x →
      act (μ ^ N.factorial) x = x := by
    intro μ hμ i j hij hj he
    have hp : act (μ ^ (j - i)) x = x := by
      have h1 := congrArg (act (μ⁻¹ ^ i)) he
      rw [hmul, hmul, ← mul_pow, inv_mul_cancel₀ hμ, one_pow, honeImpl] at h1
      have e : μ ^ (j - i) = μ⁻¹ ^ i * μ ^ j := by rw [pow_sub₀ _ hμ hij.le, inv_pow, mul_comm]
      rw [e]
      exact h1.symm
    obtain ⟨q, hq⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hij) (le_trans (Nat.sub_le j i) hj)
    rw [hq]
    clear hq
    induction q with
    | zero => simp [honeImpl]
    | succ q ih => rw [Nat.mul_succ, pow_add, ← hmul, hp, ih]
  have key : ∀ μ : K, μ ≠ 0 → act (μ ^ N.factorial) x = x := by
    intro μ hμ
    obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (N + 1)) (t := hT.toFinset) (by simp [N]) (f := fun j => act (μ ^ j) x)
      (fun j _ => by simpa using hx _ (pow_ne_zero j hμ))
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact mapsToIdentity μ hμ i j hlt (by omega) he
    · exact mapsToIdentity μ hμ j i hlt (by omega) he.symm
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq a (Nat.factorial_pos N)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact ha (by rw [← hμ, zero_pow (Nat.factorial_pos N).ne'])
  rw [← hμ]
  exact key μ hμ0
theorem comapMvPolynomial (hS : S.lamInProof) (h : S.IsPrimeTrdegCondition D) (hc : S.LocGeneralPositionCondition D) : Hom D := by
  classical
  have hfix : ∀ a : k, a ≠ 0 →
      D.comap (MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) :
        S.R →ₐ[k] S.R) = D :=
    actEqX _ (S.hcritAppIdentity hS)
      (fun a D' => D'.comap (MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) :
        S.R →ₐ[k] S.R))
      (fun a b D' => by
        ext P
        simp only [Ideal.mem_comap]
        rw [bindIdentity_9, mul_comm])
      (fun D' => by
        ext P
        simp only [Ideal.mem_comap]
        rw [bindEqP_4])
      D (fun a ha => ⟨comapGtMul S ha h, fun hl => hc (locInProof_53 S ha hl)⟩)
  intro P hP m
  have := h.1
  let Q : Polynomial (S.R ⧸ D) := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.monomial j (Ideal.Quotient.mk D (MvPolynomial.homogeneousComponent j P))
  let dualNumber_37 : k →+* S.R ⧸ D := (Ideal.Quotient.mk D).comp MvPolynomial.C
  have oneLeExpExp : ∀ a : k, a ≠ 0 → Q.IsRoot (dualNumber_37 a) := by
    intro a ha
    have h1 : MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) P ∈ D := by
      have : P ∈ D.comap (MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) :
        S.R →ₐ[k] S.R) := (hfix a ha).symm ▸ hP
      exact Ideal.mem_comap.mp this
    rw [bindEqRange] at h1
    have h2 := Ideal.Quotient.eq_zero_iff_mem.mpr h1
    rw [Polynomial.IsRoot, Polynomial.eval_finsetSum, ← h2, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_monomial, map_mul, map_pow, dualNumber_37, RingHom.comp_apply]
    ring
  have hinf : Set.Infinite {x | Q.IsRoot x} := by
    have h0 : ({0}ᶜ : Set k).Infinite := (Set.finite_singleton 0).infinite_compl
    refine Set.Infinite.mono ?_ (h0.image dualNumber_37.injective.injOn)
    rintro _ ⟨a, ha, rfl⟩
    exact oneLeExpExp a ha
  have hQ : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q hinf
  by_cases hm : m ≤ P.totalDegree
  · have h3 := congrArg (fun q : Polynomial (S.R ⧸ D) => q.coeff m) hQ
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero,
      Finset.sum_ite_eq', Finset.mem_range] at h3
    split_ifs at h3 with hlt
    · exact Ideal.Quotient.eq_zero_iff_mem.mp h3
    · omega
  · rw [MvPolynomial.homogeneousComponent_eq_zero m P (by omega)]
    exact D.zero_mem
open MvPolynomial in
theorem bindEqPow {ι : Type} {P : MvPolynomial ι k} {m : ℕ} (hP : P.IsHomogeneous m)
    (c : k) : bind₁ (fun i => C c * X i) P = C (c ^ m) * P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [bind₁_monomial]
  have hdegImpl : ∑ i ∈ s.support, s i = m := by
    have := hP (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [Finset.prod_congr rfl (fun i _ => mul_pow (C c) (X i) (s i)), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdegImpl, monomial_eq, Finsupp.prod, ← map_pow]
  ring

open MvPolynomial in
theorem bindEqRange_2 {ι : Type} (P : MvPolynomial ι k) (c : k) :
    bind₁ (fun i => C c * X i) P =
      ∑ j ∈ Finset.range (P.totalDegree + 1), C (c ^ j) * homogeneousComponent j P := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    bindEqPow (homogeneousComponent_isHomogeneous j P) c

open MvPolynomial in
theorem totalDegreeSwap {ι : Type} (J : Ideal (MvPolynomial ι k)) (U : Set k)
    (hU : U.Infinite) (h : ∀ c ∈ U, ∀ P ∈ J, bind₁ (fun i => C c * X i) P ∈ J) : Hom J := by
  intro P hP m
  by_cases hm : m < P.totalDegree + 1
  swap
  · rw [homogeneousComponent_eq_zero _ _ (by omega)]
    exact J.zero_mem
  by_contra hn
  let q := (Ideal.Quotient.mkₐ k J).toLinearMap
  have hq : q (homogeneousComponent m P) ≠ 0 := by
    simpa [q, Ideal.Quotient.eq_zero_iff_mem] using hn
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k (MvPolynomial ι k ⧸ J),
      f (q (homogeneousComponent m P)) ≠ 0 := by
    by_contra H
    push Not at H
    exact hq ((Module.forall_dual_apply_eq_zero_iff k _).mp H)
  let Q : Polynomial k := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (f (q (homogeneousComponent j P))) * Polynomial.X ^ j
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hU.mono fun c hc => ?_
    have h1 := h c hc P hP
    rw [bindEqRange_2] at h1
    have h2 : f (q (∑ j ∈ Finset.range (P.totalDegree + 1),
        C (c ^ j) * homogeneousComponent j P)) = 0 := by
      have : q (∑ j ∈ Finset.range (P.totalDegree + 1),
          C (c ^ j) * homogeneousComponent j P) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr h1
      rw [this, map_zero]
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot, Q, Polynomial.eval_finset_sum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h2, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul', map_smul, map_smul, smul_eq_mul, mul_comm]
  have hc := congrArg (fun R => Polynomial.coeff R m) hQ
  simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_ite_eq] at hc
  simp only [Finset.mem_range, hm, if_true] at hc
  exact hf hc

open MvPolynomial in
theorem bindMembership_12 (c : k) {P : S.R} (hP : P ∈ S.I) :
    bind₁ (fun i => C c * X i) P ∈ S.I := by
  rw [bindEqRange_2]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (S.hom P hP j)

open MvPolynomial in
theorem bindIdentity_8 (c : k) :
    (bind₁ (fun i => C c * X i) : S.R →ₐ[k] S.R).comp (bind₁ S.F) =
      (bind₁ S.F).comp (bind₁ (fun i => C (c ^ S.d) * X i)) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, bind₁_X_right, map_mul, algHom_C, algebraMap_eq]
  exact bindEqPow (S.isHomogeneousInProof i) c

open MvPolynomial in
theorem pushIdentity_18 (c : k) (J : Ideal S.R) :
    S.push (J.comap (bind₁ fun i => C c * X i)) =
      (S.push J).comap (bind₁ fun i => C (c ^ S.d) * X i) := by
  ext P
  simp only [TwoLeIdealMvPolynomialTrdegData.push, Ideal.mem_comap]
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, bindIdentity_8]

open MvPolynomial in
theorem pushIdentity_17 (c : k) (J : Ideal S.R) (j : ℕ) :
    S.push^[j] (J.comap (bind₁ fun i => C c * X i)) =
      (S.push^[j] J).comap (bind₁ fun i => C (c ^ S.d ^ j) * X i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pushIdentity_18,
      ← pow_mul, ← pow_succ]

theorem pushBound_2 {J : Ideal S.R} (hJImpl : J.IsPrime) (hI : S.I ≤ J) :
    (S.push J).IsPrime ∧ S.I ≤ S.push J := by
  refine ⟨Ideal.IsPrime.comap _, fun P hP => ?_⟩
  exact hI (S.maps P hP)

theorem pushBound_6 {J : Ideal S.R} (hJImpl : J.IsPrime) (hI : S.I ≤ J) (j : ℕ) :
    (S.push^[j] J).IsPrime ∧ S.I ≤ S.push^[j] J := by
  induction j with
  | zero => exact ⟨hJImpl, hI⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact @pushBound_2 _ _ _ S _ ih.1 ih.2

theorem pushIff_6 {J : Ideal S.R} (hJImpl : J.IsPrime) (hI : S.I ≤ J) (j : ℕ) :
    S.IsPrimeTrdegCondition (S.push^[j] J) ↔ S.IsPrimeTrdegCondition J := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', S.toTwoLeIdealMvPolynomialTrdegData.pushIff_2 (pushBound_6 S hJImpl hI j).1
      (pushBound_6 S hJImpl hI j).2, ih]

theorem intermediateFieldPos_4 {Ω : Type} [Field Ω] [Algebra k Ω] {y : S.ι → Ω} (hy : S.subringInProof_3 y) :
    0 < (IntermediateField.adjoin k (Set.range fun i => y (.inl i))).relfinrank (S.detIdentity_2 y) := by
  set A := IntermediateField.adjoin k (Set.range fun i => y (.inl i))
  have hAB : A ≤ S.detIdentity_2 y := IntermediateField.adjoin.mono _ _ _ (by
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩)
  have hmem : ∀ a, y (.inl a) ∈ A := fun a => IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  let φ : MvPolynomial (Fin S.n) k →+* A :=
    (MvPolynomial.aeval fun a => (⟨y (.inl a), hmem a⟩ : A)).toRingHom
  have hint : ∀ x ∈ Set.range y, IsIntegral A x := by
    rintro _ ⟨i, rfl⟩
    rcases i with a | j
    · exact (isIntegral_algebraMap (x := (⟨y (.inl a), hmem a⟩ : A)))
    · obtain ⟨χ, hOptionEquivLeftEqBy, hχ⟩ := S.integral j
      refine ⟨χ.map φ, hOptionEquivLeftEqBy.map φ, ?_⟩
      have h0 := hy hχ
      simp only [colLeSpan, RingHom.mem_ker] at h0
      rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h0
      have hφ : ((MvPolynomial.aeval y : MvPolynomial S.ι k →ₐ[k] Ω) :
          MvPolynomial S.ι k →+* Ω).comp
          (MvPolynomial.rename Sum.inl).toRingHom = (algebraMap A Ω).comp φ := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp [φ]
        · intro a
          simp [φ]
      rw [hφ] at h0
      rw [Polynomial.eval₂_map]
      simpa using h0
  have hfin : FiniteDimensional A (IntermediateField.adjoin A (Set.range y)) :=
    IntermediateField.finiteDimensional_adjoin hint
  have hle : IntermediateField.extendScalars hAB ≤ IntermediateField.adjoin A (Set.range y) := by
    rw [IntermediateField.extendScalars_le_iff]
    exact IntermediateField.adjoin_le_iff.mpr fun x hx =>
      IntermediateField.subset_adjoin A (Set.range y) hx
  have : FiniteDimensional A (IntermediateField.extendScalars hAB) :=
    Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion_injective hle)
  rw [IntermediateField.relfinrank_eq_finrank_of_le hAB]
  exact Module.finrank_pos

theorem valueNeZero_362 (hS : S.lamInProof) : (S.d : k) ≠ 0 := by
  intro h0
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.toTwoLeIdealMvPolynomialTrdegData.appIdentity_2
  have hpd : ringChar k ∣ S.d := (CharP.cast_eq_zero_iff k (ringChar k) _).mp h0
  have hd := S.two_le
  have hp0 : ringChar k ≠ 0 := fun hp => by
    rw [hp, zero_dvd_iff] at hpd
    omega
  have hpr : (ringChar k).Prime := (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right hp0
  have ht := hS (ringChar k) hpr (ringChar.Nat.cast_ringChar) Ω y hy
  have hpos := intermediateFieldPos_4 S (le_of_eq hy.symm)
  have hn := S.pos
  have h1 : ringChar k ≤ S.d ^ S.n :=
    le_trans (Nat.le_of_dvd (by omega) hpd) (Nat.le_self_pow (by omega) _)
  nlinarith

theorem nLeNcard (N : ℕ) (hN : (N : k) ≠ 0) (U : Set k) (hU : U.Finite)
    (h : ∀ c : k, c ^ N = 1 → c ∈ U) : N ≤ U.ncard := by
  have hsep : (Polynomial.X ^ N - Polynomial.C (1 : k)).Separable :=
    Polynomial.separable_X_pow_sub_C 1 hN one_ne_zero
  have hcard := Polynomial.card_rootSet_eq_natDegree (K := k) hsep (IsAlgClosed.splits _)
  rw [Polynomial.natDegree_X_pow_sub_C] at hcard
  have hsub : (Polynomial.X ^ N - Polynomial.C (1 : k)).rootSet k ⊆ U := by
    intro c hc
    rw [Polynomial.mem_rootSet] at hc
    apply h
    simpa [sub_eq_zero] using hc.2
  have := Set.ncard_le_ncard hsub hU
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hcard] at this
  exact this

theorem pushIffPush (hS : S.lamInProof) (h : S.IsPrimeTrdegCondition D) (hc : S.PushLamCondition D) : Hom D := by
  obtain ⟨π, hπ, hu⟩ := (S.toTwoLeIdealMvPolynomialTrdegData.pushIff h).mp hc
  have hfix : S.push^[π] D = D := (hu D h).mpr rfl
  have huniq : ∀ m, ∀ X, S.IsPrimeTrdegCondition X → S.push^[π * m] X = D → X = D := by
    intro m
    induction m with
    | zero => intro X _ hX; simpa using hX
    | succ m ih =>
      intro X hX hXD
      have hY : S.IsPrimeTrdegCondition (S.push^[π * m] X) :=
        (pushIff_6 S hX.1 hX.2.1 _).mpr hX
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply] at hXD
      exact ih X hX ((hu _ hY).mp hXD)
  have hdk := valueNeZero_362 S hS
  let U : Set k := {c | ∃ m, c ^ S.d ^ (π * m) = 1}
  apply totalDegreeSwap D U
  · intro hfin
    have hd := S.two_le
    have hle := nLeNcard (S.d ^ (π * (U.ncard + 1))) (by exact_mod_cast pow_ne_zero _ hdk) U
      hfin (fun c hc => ⟨_, hc⟩)
    have h2 : U.ncard + 1 ≤ S.d ^ (π * (U.ncard + 1)) :=
      le_trans (Nat.lt_two_pow_self).le
        (le_trans (Nat.pow_le_pow_left hd _)
          (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left _ hπ)))
    omega
  · rintro c ⟨m, hm⟩ P hP
    have hX : (D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i)) = D := by
      have hpr :
          (D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i)).IsPrime :=
        Ideal.IsPrime.comap _ (hK := h.1)
      have hI : S.I ≤ D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i) :=
        fun Q hQ => h.2.1 (bindMembership_12 S c hQ)
      have hpushImpl : S.push^[π * m]
          (D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i)) = D := by
        rw [pushIdentity_17, hm, Function.iterate_mul, Function.iterate_fixed hfix]
        ext Q
        simp
      refine huniq m _ ?_ hpushImpl
      exact (pushIff_6 S hpr hI _).mp (hpushImpl ▸ h)
    rw [← hX] at hP
    exact hP
theorem mvPolynomialIdentity_619 {ι K : Type} [Field K] [Algebra k K] {P : MvPolynomial ι k} {m : ℕ}
    (hP : P.IsHomogeneous m) (c : K) (y : ι → K) :
    MvPolynomial.aeval (c • y) P = c ^ m * MvPolynomial.aeval y P := by
  classical
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hP.degree_eq_sum_deg_support hd, ← Finset.prod_pow_eq_pow_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  ring

theorem subringInProof_283 {K : Type} [Field K] [Algebra k K] {y : S.ι → K} (h : S.subringInProof_3 y) (c : K) :
    S.subringInProof_3 (c • y) := by
  classical
  intro P hP
  rw [ValuationHeightToolkit.colLeSpan, RingHom.mem_ker, ← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mvPolynomialIdentity_619 (MvPolynomial.homogeneousComponent_isHomogeneous i P)]
  have h2 := h (S.hom P hP i)
  rw [ValuationHeightToolkit.colLeSpan, RingHom.mem_ker] at h2
  rw [h2, mul_zero]

theorem valuationBound_104 {ι Ω : Type} [Fintype ι] [Field Ω] (O : ValuationSubring Ω) (y : ι → Ω)
    (i : ι) : O.valuation (y i) ≤ ValuationHeightToolkit.valueGroupInProof O y :=
  Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ i)

theorem valuationLePow_20 {ι Ω : Type} [Fintype ι] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hO : ValuationHeightToolkit.Over k O) {P : MvPolynomial ι k} {m : ℕ} (hP : P.IsHomogeneous m) (y : ι → Ω) :
    O.valuation (MvPolynomial.aeval y P) ≤ ValuationHeightToolkit.valueGroupInProof O y ^ m := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le _ fun d hd => ?_
  rw [map_mul, map_prod, hP.degree_eq_sum_deg_support hd, ← Finset.prod_pow_eq_pow_sum]
  have h1 : O.valuation (algebraMap k Ω (P.coeff d)) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr (hO _)
  have h2 : ∏ i ∈ d.support, O.valuation (y i ^ d i) ≤ ∏ i ∈ d.support, ValuationHeightToolkit.valueGroupInProof O y ^ d i :=
    Finset.prod_le_prod fun i _ => by
      rw [map_pow]; exact pow_le_pow_left' (valuationBound_104 O y i) _
  calc _ ≤ 1 * ∏ i ∈ d.support, ValuationHeightToolkit.valueGroupInProof O y ^ d i := mul_le_mul' h1 h2
    _ = _ := one_mul _

theorem wEqZero_21 {K : Type} [Field K] [Algebra k K] {w : S.ι → K} (h : S.subringInProof_3 w)
    (h0 : ∀ i, w (.inl i) = 0) : w = 0 := by
  classical
  funext i
  rcases i with i | j
  · exact h0 i
  show w (.inr j) = 0
  by_contra hj
  obtain ⟨χ, hχ, hTrivSqZeroExt⟩ := S.integral j
  have hpmImpl : (χ.map ((algebraMap k K).comp MvPolynomial.constantCoeff)).Monic := hχ.map _
  have oneLeExpExp : ∀ c : K,
      (χ.map ((algebraMap k K).comp MvPolynomial.constantCoeff)).IsRoot (c * w (.inr j)) := by
    intro c
    have hc := subringInProof_283 S h c hTrivSqZeroExt
    rw [ValuationHeightToolkit.colLeSpan, RingHom.mem_ker] at hc
    have hcomp : ((MvPolynomial.aeval (c • w)).toRingHom.comp
        (MvPolynomial.rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom) =
        (algebraMap k K).comp MvPolynomial.constantCoeff := by
      refine RingHom.ext fun P => ?_
      have hz : (c • w) ∘ Sum.inl = (0 : Fin S.n → K) := funext fun i => by simp [h0]
      simp [MvPolynomial.aeval_rename, hz]
    have key := Polynomial.hom_eval₂ χ
      (MvPolynomial.rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
      (MvPolynomial.aeval (c • w)).toRingHom (MvPolynomial.X (Sum.inr j))
    rw [hcomp] at key
    have e1 : (MvPolynomial.aeval (c • w)).toRingHom (χ.eval₂
        (MvPolynomial.rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
        (MvPolynomial.X (Sum.inr j))) = 0 := hc
    have e2 : (MvPolynomial.aeval (R := k) (c • w)).toRingHom (MvPolynomial.X (Sum.inr j)) =
        c * w (.inr j) := by simp
    rw [e1, e2] at key
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    exact key.symm
  haveI : Infinite K := Infinite.of_injective (algebraMap k K) (algebraMap k K).injective
  have hinj : Function.Injective fun c : K => c * w (.inr j) :=
    fun a b hab => mul_right_cancel₀ hj hab
  exact (Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨c, rfl⟩; exact oneLeExpExp c)
    (Polynomial.finite_setOfPred_isRoot hpmImpl.ne_zero)

theorem inlNeZero_3 {K : Type} [Field K] [Algebra k K] {w : S.ι → K} (h : S.subringInProof_3 w) (hw : w ≠ 0) :
    ∃ i, S.eNNRealIdentity w (.inl i) ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, w (.inl i) ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hw (wEqZero_21 S h hc)
  by_contra hc
  push_neg at hc
  let O' : ValuationSubring (RatFunc K) := (RatFunc.inftyValuation K).valuationSubring
  have hC : ∀ a : K, a ≠ 0 → RatFunc.inftyValuation K (algebraMap K (RatFunc K) a) = 1 :=
    fun a ha => by rw [RatFunc.algebraMap_eq_C]; exact RatFunc.inftyValuation.C K ha
  have hO' : ValuationHeightToolkit.Over k O' := fun c => by
    rw [Valuation.mem_valuationSubring_iff, IsScalarTower.algebraMap_apply k K (RatFunc K)]
    by_cases hc0 : c = 0
    · simp [hc0]
    · exact (hC _ ((map_ne_zero (algebraMap k K)).mpr hc0)).le
  let w' : S.ι → RatFunc K := (RatFunc.X : RatFunc K) • fun i => algebraMap K (RatFunc K) (w i)
  have hw' : S.subringInProof_3 w' := by
    refine subringInProof_283 S ?_ _
    intro P hP
    have := h hP
    rw [ValuationHeightToolkit.colLeSpan, RingHom.mem_ker] at this ⊢
    rw [show (fun i => algebraMap K (RatFunc K) (w i)) = algebraMap K (RatFunc K) ∘ w from rfl,
      MvPolynomial.aeval_algebraMap_apply, this, map_zero]
  have valuationWithZero_4 := S.pole (RatFunc K) w' O' hO' hw'
  have hl : ValuationHeightToolkit.valueGroupInProof O' (fun i => MvPolynomial.aeval w' (S.F (.inl i))) ≤ 1 := by
    refine Finset.sup_le fun i _ => ?_
    show O'.valuation (MvPolynomial.aeval ((RatFunc.X : RatFunc K) •
      fun i => algebraMap K (RatFunc K) (w i)) (S.F (.inl i))) ≤ 1
    rw [mvPolynomialIdentity_619 (S.isHomogeneousInProof _),
      show (fun i => algebraMap K (RatFunc K) (w i)) = algebraMap K (RatFunc K) ∘ w from rfl,
      MvPolynomial.aeval_algebraMap_apply]
    have : MvPolynomial.aeval w (S.F (.inl i)) = 0 := hc i
    rw [this, map_zero, mul_zero, map_zero]
    exact zero_le'
  have hr : 1 < O'.valuation (w' (.inl i₀)) := by
    rw [← not_le, O'.valuation_le_one_iff, Valuation.mem_valuationSubring_iff]
    simp only [w', Pi.smul_apply, smul_eq_mul, map_mul, RatFunc.inftyValuation.X, hC _ hi₀, mul_one]
    simp
  have hr' : 1 < ValuationHeightToolkit.valueGroupInProof O' fun i => w' (.inl i) :=
    hr.trans_le (valuationBound_104 O' (fun i => w' (.inl i)) i₀)
  rw [max_eq_left hl, max_eq_right hr'.le] at valuationWithZero_4
  exact (one_lt_pow' hr' (by have := S.two_le; omega)).ne valuationWithZero_4

theorem mvPolynomialIffValuation_2 {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hO : ValuationHeightToolkit.Over k O) (z : ι → Ω) (hz : ∀ i, z i ∈ O) :
    ∃ (κ : Type) (_ : Field κ) (_ : Algebra k κ) (w : ι → κ), ∀ P : MvPolynomial ι k,
      MvPolynomial.aeval w P = 0 ↔ O.valuation (MvPolynomial.aeval z P) < 1 := by
  let φ : k →+* O := (algebraMap k Ω).codRestrict O hO
  let r : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  letI : Algebra k (IsLocalRing.ResidueField O) := (r.comp φ).toAlgebra
  let z' : ι → O := fun i => ⟨z i, hz i⟩
  refine ⟨IsLocalRing.ResidueField O, inferInstance, this, fun i => r (z' i), fun P => ?_⟩
  have e1 : MvPolynomial.aeval (fun i => r (z' i)) P = r (MvPolynomial.eval₂ φ z' P) := by
    rw [MvPolynomial.eval₂_comp_left]; rfl
  have e2 : ((MvPolynomial.eval₂ φ z' P : O) : Ω) = MvPolynomial.aeval z P := by
    rw [MvPolynomial.aeval_def]
    exact MvPolynomial.eval₂_comp_left O.subtype φ z' P
  rw [e1, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff, e2]

theorem mulIff_71 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a ≠ 0) :
    (a⁻¹ * b ≤ 1 ↔ b ≤ a) ∧ (1 ≤ a⁻¹ * b ↔ a ≤ b) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · calc b = a * (a⁻¹ * b) := by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      _ ≤ a * 1 := mul_le_mul' le_rfl h
      _ = a := mul_one a
  · calc a⁻¹ * b ≤ a⁻¹ * a := mul_le_mul' le_rfl h
      _ = 1 := inv_mul_cancel₀ ha
  · calc a = a * 1 := (mul_one a).symm
      _ ≤ a * (a⁻¹ * b) := mul_le_mul' le_rfl h
      _ = b := by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  · calc 1 = a⁻¹ * a := (inv_mul_cancel₀ ha).symm
      _ ≤ a⁻¹ * b := mul_le_mul' le_rfl h

theorem inlIdentity_15 {Ω : Type} [Field Ω] [Algebra k Ω] {y : S.ι → Ω} (h : S.subringInProof_3 y) (O : ValuationSubring Ω) (hO : Over k O) :
    valueGroupInProof O (S.eNNRealIdentity y) = valueGroupInProof O y ^ S.d ∧ valueGroupInProof O (fun i => y (.inl i)) = valueGroupInProof O y := by
  classical
  haveI : Nonempty S.ι := ⟨.inl ⟨0, S.pos⟩⟩
  have hsup : ∀ z : S.ι → Ω, ∃ i, O.valuation (z i) = ValuationHeightToolkit.valueGroupInProof O z := fun z => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => O.valuation (z i))
    exact ⟨i, hi.symm⟩
  obtain ⟨i, hi⟩ := hsup y
  have hnorm : y i ≠ 0 → ∃ (κ : Type) (_ : Field κ) (_ : Algebra k κ) (w : S.ι → κ), S.subringInProof_3 w ∧
      (∀ j, w j = 0 ↔ O.valuation (y j) < O.valuation (y i)) ∧ ∀ j,
        (S.eNNRealIdentity w j = 0 ↔ O.valuation (S.eNNRealIdentity y j) < O.valuation (y i) ^ S.d) := by
    intro hyi
    have hvImpl : O.valuation (y i) ≠ 0 := by simpa using hyi
    have hvalImpl : ∀ j, O.valuation (((y i)⁻¹ • y) j) = (O.valuation (y i))⁻¹ * O.valuation (y j) :=
      fun j => by simp
    have hz : ∀ j, ((y i)⁻¹ • y) j ∈ O := fun j => by
      rw [← O.valuation_le_one_iff, hvalImpl, (mulIff_71 hvImpl).1]
      exact hi ▸ valuationBound_104 O y j
    obtain ⟨κ, _, _, w, hw⟩ := mvPolynomialIffValuation_2 O hO _ hz
    have hdiscInProof_2 : S.subringInProof_3 w := fun P hP => by
      have h1 := subringInProof_283 S h (y i)⁻¹ hP
      rw [ValuationHeightToolkit.colLeSpan, RingHom.mem_ker] at h1 ⊢
      rw [hw, h1, map_zero]
      exact zero_lt_one
    refine ⟨κ, inferInstance, inferInstance, w, hdiscInProof_2, fun j => ?_, fun j => ?_⟩
    · have := hw (MvPolynomial.X j)
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, hvalImpl] at this
      rw [this, ← not_le, ← not_le, (mulIff_71 hvImpl).2]
    · have := hw (S.F j)
      have hs : MvPolynomial.aeval ((y i)⁻¹ • y) (S.F j) = (y i)⁻¹ ^ S.d * S.eNNRealIdentity y j :=
        mvPolynomialIdentity_619 (S.isHomogeneousInProof j) _ _
      have hv' : O.valuation (y i) ^ S.d ≠ 0 := pow_ne_zero _ hvImpl
      rw [hs, map_mul, map_pow, map_inv₀, inv_pow] at this
      exact this.trans (by rw [← not_le, ← not_le, (mulIff_71 hv').2])
  have h2 : ValuationHeightToolkit.valueGroupInProof O (fun i => y (.inl i)) = ValuationHeightToolkit.valueGroupInProof O y := by
    refine le_antisymm (Finset.sup_le fun j _ => valuationBound_104 O y (.inl j)) ?_
    rw [← hi]
    by_contra hlt
    push_neg at hlt
    have hyi : y i ≠ 0 := fun h0 => by simp [h0] at hlt
    obtain ⟨κ, _, _, w, hdiscInProof_2, hw, -⟩ := hnorm hyi
    have h0 : w = 0 := wEqZero_21 S hdiscInProof_2 fun j =>
      (hw _).mpr ((valuationBound_104 O (fun i => y (.inl i)) j).trans_lt hlt)
    exact lt_irrefl _ ((hw i).mp (by rw [h0]; rfl))
  refine ⟨le_antisymm (Finset.sup_le fun j _ => valuationLePow_20 O hO (S.isHomogeneousInProof j) y) ?_, h2⟩
  rw [← hi]
  by_cases hyi : y i = 0
  · rw [hyi, map_zero, zero_pow (by have := S.two_le; omega)]
    exact zero_le'
  obtain ⟨κ, _, _, w, hdiscInProof_2, hw, hF⟩ := hnorm hyi
  have hw0 : w ≠ 0 := fun h0 => lt_irrefl _ ((hw i).mp (by rw [h0]; rfl))
  obtain ⟨j, hj⟩ := inlNeZero_3 S hdiscInProof_2 hw0
  exact (not_lt.mp fun hlt => hj ((hF _).mpr hlt)).trans (valuationBound_104 O _ _)
end ValuationHeightToolkit.EvenAevalIdentityValuationData
