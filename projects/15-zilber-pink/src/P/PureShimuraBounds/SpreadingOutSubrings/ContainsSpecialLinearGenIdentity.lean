import P.PureShimuraBounds.SpreadingOutSubrings.EtaleAway2
import P.PureShimuraBounds.SpreadingOutSubrings.FrameConditionCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections.BallDifferentiableOnCondition.N
open Set Function PureShimura.IntegralLieConnections.P PureShimura.SubmoduleEqvCondition NumberField Filter Topology Matrix
open MvPolynomial (aeval X eval₂ eval₂Hom)
open GradedRingModels (AlgebraicNumbersImpl subgroupInProof SubgroupMatRangeMatData Is)
open IntegralAffineCharts (DetIdentityAlgAlgebraicNumbersToData SubmoduleSubalgebraMonoConditionData PrimrecPrimrecRelCondition)
open PureShimuraBounds PureShimuraBounds.C

section
variable {A B τ : Type} [CommRing A] [CommRing B] {R : ℕ}
theorem injectiveIff_4 {S : Subring B} (κ' : A →+* S) (t' : τ → S) {κ : A →+* B} {t : τ → B} (h1 : ∀ a, (κ' a).1 = κ a)
    (h2 : ∀ b, (t' b).1 = t b) : Injective (eval₂Hom κ' t') ↔ Injective (eval₂Hom κ t) := by
  rw [show eval₂Hom κ t = S.subtype.comp (eval₂Hom κ' t') from MvPolynomial.ringHom_ext (by simp [h1]) (by simp [h2])]
  exact (Injective.of_comp_iff Subtype.val_injective _).symm
theorem coeffMembershipIdentity_6 (f : A →+* B) (i : Injective f) {ρ : τ → A} {a : A} (h : AnalyticOnNhdBallMapsToKroneckerData R (f ∘ ρ) (f a)) : AnalyticOnNhdBallMapsToKroneckerData R ρ a :=
  h.imp fun P p => ⟨p.1, i (p.2.trans (AlgHom.congr_fun (MvPolynomial.comp_aeval ρ f.toIntAlgHom) P).symm)⟩
theorem aMemSubring {ρ : τ → A} {a : A} (h : AnalyticOnNhdBallMapsToKroneckerData R ρ a) : a ∈ Subring.closure (range ρ) := by
  obtain ⟨P, -, rfl⟩ := h
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => pow_mem (Subring.subset_closure (mem_range_self i)) _)
theorem aMemRange_2 (f : A →+* B) (i : Injective f) {ρ : τ → A} {a : A} (h : f a ∈ Subring.closure (range (f ∘ ρ))) :
    a ∈ Subring.closure (range ρ) := by
  rw [range_comp, ← RingHom.map_closure] at h
  obtain ⟨a', p, e⟩ := h
  exact i e ▸ p
end
variable {T : subgroupInProof} {D : Dt} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {s : matrixInProof_3.DepTauCardDepData} {l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l}
  {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {E₀ : Matrix (Fin s.N) (Fin D.n) ℂ}
theorem fMemAdjoin {O : Subring AlgebraicNumbersImpl} {R : ℕ} (h : ∀ z, IsAlgebraicSubringCondition R z → z ∈ O) {f : T.R} (p : M.submoduleAddSubmonoid m R f) : f ∈ Algebra.adjoin O (range m.z) := by
  obtain ⟨P, p, rfl⟩ := p
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun e _ => mul_mem (Subalgebra.algebraMap_mem _ (⟨_, h _ (p.2 e)⟩ : O)) (prod_mem fun i _ => pow_mem (idealEqTop i) _)
theorem existsSubsemiringDep (pt : FamIsAlgClosedCondition) (a : submoduleInProof_22 o m H 𝒬 E₀) (u0 : a.u ≠ 0) (e : a.A →+* ℂ) : ∃ g, subsemiringDep a.P 𝒬 e g := by
  obtain ⟨σ, x, h⟩ := ((pt T m _).1 a.tocontinuousOnFinsetSum).2.2 u0 e
  obtain ⟨g, p⟩ := (a.fr x _ h).1
  have := existsSubsemiringDepUnits p σ.symm.toRingHom
  rw [show σ.symm.toRingHom.comp (σ.toRingHom.comp e) = e from RingHom.ext fun _ => σ.symm_apply_apply _] at this
  exact ⟨_, this⟩

theorem sMemEval (pt : FamIsAlgClosedCondition) {C₀ C : D.BaseBaseIsAlgebraicYData} (matInProof_16 : Is o 1 C₀ 3 m) {ε : m.κ ≃ Fin (C.r 3)} (is : Is o 1 C 3 m)
    (li : MulSemiringActionCarrier.ProjectiveVarietiesCondition_3 C o m ε) {r : ℕ} (a : Fin r → submoduleInProof_22 o m H 𝒬 E₀) (u0 : ∀ i, (a i).u ≠ 0) (hk : ∀ i j, DenEqvCondition (a i) (a j)) {K : IntegralAffineCharts.dualNumber}
    (submoduleZMod_8 : FiniteDimensional ℚ K) (j : K →+* AlgebraicNumbersImpl) (hj : ∀ a, (j a).1 = a) (hKMembership_4 : C.ζ 3 ∈ K) {ξ : 𝓞 K} {d₀ N₀ N' R₀ : ℕ}
    {ϑ : Fin 2 → AlgebraicNumbersImpl} (d0 : 0 < d₀) (n0 : 0 < N₀) (v1 : d₀ ∣ N₀) (v2 : 2 ∣ N₀) (v3 : (isKillingDistinct s.L ℤ).det.natAbs ∣ N₀) (gLePow : N' ∣ N₀)
    (t0 : ϑ 0 = j ξ) (t1 : ϑ 1 = (d₀ : AlgebraicNumbersImpl)⁻¹) (cs : ∀ i, ↑(a i).cs = range ϑ) {O : Subring AlgebraicNumbersImpl} (hO : O = .closure (range ϑ))
    (genIdentity : ∀ b : 𝓞 K, j b ∈ O) (evalEqFderiv : ∀ c ∈ m.χ, ∃ (k : ℕ) (b : Fin r → T.R), (∀ i, b i ∈ Algebra.adjoin O (range m.z)) ∧
      m.optionEquivLeftEqZero c ^ k = ∑ i, b i * (a i).u) (ρ : ∀ i, Fin 2 ⊕ Option m.κ → (a i).A)
    (r1 : ∀ i, T.φ (ρ i (.inl 0)) = T.ι (algebraMap AlgebraicNumbersImpl T.R (ϑ 0)))
    (r2 : ∀ i l, T.φ (ρ i (.inr (some l))) = T.ι (m.z l) / T.ι (m.z ((a i).I 0))) (hLe_87 : T.k ≤ R₀) (subgroupInProof_126 : subgroupInProof_3 R₀ ξ)
    (evalInProof : ∀ i, IsJacobsonRing (a i).A)
    (st : ∀ i (N : ℕ), 0 < N → SubmoduleSubalgebraMonoConditionData (algebraMap (a i).A (Localization.Away (N : (a i).A)) ∘ (a i).P.t) →
      (∀ e : (a i).A →+* ℂ, ∃ g, subsemiringDep (a i).P 𝒬 e g) → SubmoduleSubalgebraMonoConditionData (algebraMap (a i).A (Localization.Away (N' : (a i).A)) ∘ (a i).P.t) ∧
        PrimeIsAlgClosedCondition_11 N₀ (a i).P 𝒬 ∧ IdealIsMaximalCondition_3 N₀ R₀ (ρ i) (a i).P 𝒬) :
    ∃ (W : DetIdentityAlgAlgebraicNumbersToData D C s K) (ψ : W.F ≃+* T.F), SubgroupRangeCondition R₀ W ∧ IntegralAffineCharts.periodPair_4 o m ε W ψ ∧ ∀ G : W.FinFiniteDimensionalAlgebraicData H N₀ → W.FinFiniteDimensionalAlgebraicData H N₀, PrimrecPrimrecRelCondition (G · |>.fin) ∧
      PrimrecPrimrecRelCondition (G · |>.gen) ∧ PrimrecPrimrecRelCondition (G · |>.evalEqFderiv) ∧ PrimrecPrimrecRelCondition (G · |>.etaleLam) ∧ PrimrecPrimrecRelCondition (G · |>.mvPolynomialIff_4) ∧ PrimrecPrimrecRelCondition (G · |>.fr) ∧ PrimrecPrimrecRelCondition (G · |>.constantCoeffEqAlgebraMap) ∧ PrimrecPrimrecRelCondition (G · |>.hk) := by
  classical
  have va := fullCondition_2
  choose δ hδ using fun i => detIsHomogeneous (m.z1Impl i)
  obtain ⟨c1, c2⟩ := aevalIdentity_3 O is li
  have isAdicCompleteSpan : ∀ i, ∀ c ∈ (a i).cs, c ∈ O := fun i c p => hO.ge (Subring.subset_closure ((cs i).le p))
  have mulNotMemNonunits := fun j => (subringClosure (a j).tocontinuousOnFinsetSum (isAdicCompleteSpan j)).1
  have U : ∀ j, ∃ A ∈ C.𝒯 3, ∃ (k d : ℕ) (Q : MvPolynomial (Fin (C.r 3)) AlgebraicNumbersImpl), (∀ e, Q.coeff e ∈ O) ∧ Q.IsHomogeneous d ∧
      aeval (m.z ∘ ε.symm) ((X (ε ((a j).I 0)) * ∏ l ∈ A, X l) * Q) = (a j).u ^ (k + 1) := fun j => by
    obtain ⟨c, p, d1, d2, -⟩ := (subringClosure (a j).tocontinuousOnFinsetSum (isAdicCompleteSpan j)).2
    obtain ⟨A, q, h⟩ := c1 c p
    obtain ⟨k, u, u1, primrecGtUnpair⟩ := d1
    obtain ⟨k', u', wittVector, u4⟩ := Dv.inlMemInr fun l p => (h l p).trans d2
    obtain ⟨k, d, Q, p', p, e⟩ := coeffEqPow ε (f := m.z ((a j).I 0) * ∏ l ∈ A, m.z (ε.symm l)) (j := 1 + A.card) (subgroupInProof.totalDegreeLeC (m.z1Impl _)
      fun t x => by simp [fun i => matrixIffPow.1 (m.z1Impl i) t x, Finset.prod_mul_distrib]) (a j).hu.1 (mulNotMemNonunits j)
      ⟨k + k', _, mul_mem u1 wittVector, by rw [pow_add, primrecGtUnpair, u4, mul_mul_mul_comm]⟩
    exact ⟨A, q, k, d, Q, p', p, by simpa using e⟩
  choose A hA k d Q countableAlgebraicNumbers hQ eQImpl using U
  have V : ∀ q : Finset (Fin (C.r 3)) × Fin (C.r 3), ∃ (M : ℕ) (b : Fin r → MvPolynomial (Fin (C.r 3)) AlgebraicNumbersImpl), (∀ j e, (b j).coeff e ∈ O) ∧ (q.1 ∈ C.𝒯 3 →
      (∏ l ∈ insert q.2 q.1, m.z (ε.symm l)) ^ M = ∑ j, aeval (m.z ∘ ε.symm) (b j) * (a j).u ^ (k j + 1)) := fun q => by
    by_cases h : q.1 ∈ C.𝒯 3
    · obtain ⟨c, p, v⟩ := c2 _ h q.2
      obtain ⟨_, b, b1Impl, b2Impl⟩ := evalEqFderiv c p
      exact (mvPolynomialEqAeval_12 ε mulNotMemNonunits b1Impl b2Impl (prod_mem fun _ _ => idealEqTop _) v fun j => k j + 1).imp fun _ h => h.imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, 0, fun _ _ => zero_mem O, (absurd · h)⟩
  choose M b cbImpl hb using V
  have : NumberField K := ⟨⟩
  obtain ⟨g, γ, hγ⟩ := Module.Finite.exists_fin (R := ℤ) (M := 𝓞 K)
  let κ := j.comp (algebraMap (𝓞 K) K)
  have hMulIdentity_508 : ∀ N, d₀ ∣ N → ∀ c ∈ range ϑ, ∃ b, κ b = N * c := by
    rintro _ ⟨N, rfl⟩
    exact forall_mem_range.2 (Fin.forall_fin_two.2 ⟨⟨(d₀ * N : ℕ) * ξ, by rw [map_mul, map_natCast, t0]; rfl⟩, N, by
      rw [map_natCast, t1, Nat.cast_mul, mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 d0.ne'), one_mul]⟩)
  have coeffIffRange := fun i N inlInr_2 (v : d₀ ∣ N) => ring1 (a i).tocontinuousOnFinsetSum (hδ _) κ hγ inlInr_2 (fun q p => hMulIdentity_508 N v q ((cs i).le p)) rfl
  have hw : ∀ i l, subInProof_6 (a i).tocontinuousOnFinsetSum (δ ((a i).I 0)) (κ ∘ γ) l ∈ (a i).A := fun i => by
    have t := Subring.closure_le.1 (closureIdentity (a i).tocontinuousOnFinsetSum (hδ _)).ge
    rintro (l | _ | l)
    exacts [(Subring.closure_le (t := (a i).A.comap (algebraMap AlgebraicNumbersImpl T.F))).2 (fun c p => t (.inr (.inl ⟨c, (cs i).ge p, rfl⟩)))
      (hO.le (genIdentity (γ l))), t (.inl rfl), t (.inr (.inr ⟨l, rfl⟩))]
  have subringInProof_25 := fun i N inlInr_2 (v : d₀ ∣ N) => localizationAwayMap inlInr_2 (coeffIffRange i N inlInr_2 v).2.1 (hw i)
  have ch := fun i => (((va T).2.2 m _).2 (a i).tosubalgebraInProof_5).1
  have hasImpl := fun i => (a i).ok.2.1
  have hx := fun i e => And.intro ((coeffIffRange i d₀ d0 dvd_rfl).2.1 ((hasImpl i e).1 ▸ ((a i).P.t e).2)) ((coeffIffRange i d₀ d0 dvd_rfl).2.2.2.1 e)
  have kl : ∀ i (d : Derivation ℤ T.F T.F) f, (∀ b, d ((a i).t b) = 0) → d f = 0 := fun i d f h => by simp [ch i d f, h]
  choose d₁ d1 e1 using fun i => existsAlgebraMapEval (Int.castRingHom ℚ) Int.cast_injective (fun q => ⟨q.den, q.num, q.den_ne_zero, by simp⟩)
    _ _ _ (hx i) (fun e c => by rw [eq_ratCast, ← map_ratCast (algebraMap AlgebraicNumbersImpl T.F), valueEqZero_185]) (fun b c => ((a i).ht c).2 b) (kl i)
  let := ((algebraMap AlgebraicNumbersImpl T.F).comp j).toAlgebra
  choose d₂ d2 e2 using fun i => existsAlgebraMapEval (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective (dNeAlgebraMap_3 K)
    _ _ _ (hx i) (fun e c => valueEqZero_185 (algebraMap AlgebraicNumbersImpl T.F) ((a i).d e) (j c)) (fun b c => ((a i).ht c).2 b) (kl i)
  have algebraicIndependentElim : ∀ i, Injective (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbersImpl T.F).comp κ) (a i).t) := fun i =>
    have p := coeffIffRange i _ (mul_pos d0 (d2 i)) (dvd_mul_right _ _)
    (injectiveIff_4 (((algebraMap AlgebraicNumbersImpl T.F).comp κ).codRestrict _ p.1) (Subring.inclusion p.2.1 ∘ (a i).P.t) (fun _ => rfl)
      fun e => (hasImpl i e).1).1 (injectiveInProof_145 (e2 i _ (mul_pos d0 (d2 i)) (dvd_mul_left _ _) _ _ (fun _ => rfl) fun e => (hasImpl i e).1))
  replace st := fun i => st i _ (mul_pos d0 (d1 i)) (by
      let := (Subring.inclusion (coeffIffRange i _ (mul_pos d0 (d1 i)) (dvd_mul_right _ _)).2.1).toAlgebra
      have := subringInProof_25 i _ (mul_pos d0 (d1 i)) (dvd_mul_right _ _)
      exact algebraMapInProof_40 (B := subringMvPolynomial (subInProof_6 (a i).tocontinuousOnFinsetSum (δ ((a i).I 0)) (κ ∘ γ)) (d₀ * d₁ i)) (dvd_refl (d₀ * d₁ i))
        (e1 i _ (mul_pos d0 (d1 i)) (dvd_mul_left _ _) _ _ (fun z => (map_intCast (Subring.subtype (subringMvPolynomial (subInProof_6 (a i).tocontinuousOnFinsetSum
          (δ ((a i).I 0)) (κ ∘ γ)) (d₀ * d₁ i))) z).trans
          (map_intCast (algebraMap ℚ T.F) z).symm) fun e => (hasImpl i e).1)) (existsSubsemiringDep pt (a i) (u0 i))
  clear e1 e2
  have detBound : ∀ (S : Type) [CommRing S], (isKillingDistinct s.L S).det = ((isKillingDistinct s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (isKillingDistinct s.L ℤ)).symm
  obtain ⟨a₀, hE⟩ := powIdentity_228 κ (hMulIdentity_508 N₀ v1) (E := ⋃ i, ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs)) (Set.toFinite _) (by
    have : ∀ P : MvPolynomial (Fin (C.r 3)) AlgebraicNumbersImpl, (∀ e, P.coeff e ∈ O) → (P.coeffs : Set AlgebraicNumbersImpl) ⊆ Subring.closure (range ϑ) :=
      fun P h z p => by obtain ⟨e, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p; exact hO.le (h e)
    exact iUnion_subset fun i => union_subset (this _ (countableAlgebraicNumbers i)) (iUnion_subset fun q => this _ (cbImpl q i)))
  obtain ⟨N₂, hN⟩ : ∃ N₂, N₂ = N₀ ^ (a₀ + 1) := ⟨_, rfl⟩
  rw [← hN] at hE
  have natDegreeEqQ : ∀ (P : MvPolynomial (Fin (C.r 3)) AlgebraicNumbersImpl) i, ↑P.coeffs ⊆ ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs : Set AlgebraicNumbersImpl) →
      ∃ P', MvPolynomial.map κ P' = .C (N₂ : AlgebraicNumbersImpl) * P := fun P i h => MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z p => by
    obtain ⟨e, q, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at q
    rw [MvPolynomial.coeff_C_mul]
    exact hE _ (mem_iUnion.2 ⟨i, h (MvPolynomial.coeff_mem_coeffs e (right_ne_zero_of_mul q))⟩)
  choose Q' hQ' using fun i => natDegreeEqQ (Q i) i subset_union_left
  choose b' hb' using fun q i => natDegreeEqQ (b q i) i ((subset_iUnion (fun q => ((b q i).coeffs : Set AlgebraicNumbersImpl)) q).trans subset_union_right)
  choose L ev hL lieLeNorm using (va T).1 ⊥
  choose π hπ _ using (va T).2.1
  choose ζ hζ using fun g l => (T.rangeIff _).2 ⟨1, _, _, subgroupInProof.matrixInProof_130 (g := g⁻¹) (m.z1Impl (ε.symm l)), T.hNeInProof_2.2, rfl⟩
  choose c hc1 hc2Impl using fun i i' g => hk i i' g (π g) (hπ g)
  have R := fun i => coeffIffRange i N₀ n0 v1
  let algebraicNumbersOfBijective : T.G → T.F ≃ₐ[AlgebraicNumbersImpl] T.F := fun g => .ofBijective ⟨π g, fun q => T.φ.injective ((hπ g _).trans (by
    rw [show T.φ (algebraMap AlgebraicNumbersImpl T.F q) = _ from algebraicNumbersEqAlgebraMap_2 q, isFractionRingRingEquivOfRingEquivEq]; exact congrArg _ ((T.ρ g⁻¹).commutes q)))⟩
    ⟨(π g).injective, surjectiveInProof_8 va (hπ g)⟩
  let W : DetIdentityAlgAlgebraicNumbersToData D C s K := ⟨T.F, fun y => L (o.sec y), fun y => ev (o.sec y), fun α => algebraicNumbersOfBijective (invFun o.mat α), T.k,
    fun α => ζ (invFun o.mat α), (algebraMap AlgebraicNumbersImpl T.F).comp κ, r, fun i => ε ((a i).I 0),
    fun i => (X (ε ((a i).I 0)) * ∏ l ∈ A i, X l) * Q' i, fun i => subringMvPolynomial (subInProof_6 (a i).tocontinuousOnFinsetSum (δ _) (κ ∘ γ)) N₀,
    fun i => up (a i).P (Subring.inclusion (R i).2.1) fun e => finrankBound _ ((a i).d e) ((R i).2.2.2.1 e), fun i => (a i).d, 𝒬, E₀,
    fun i => (a i).E, fun i i' α => c i i' (invFun o.mat α)⟩
  have integrableGt := leftInverse_invFun o.inj.1
  have sigmaInProof : ∀ x f z, W.subringInProof_10 (o.pr x) f z ↔ Val ⊥ x f z := fun x f z => by
    obtain ⟨t, e⟩ := (o.im.2 _ _).1 (o.sc _ (subalgebraLeftNeZeroOfMulMem o x)).1.symm
    exact (and_iff_right (subalgebraLeftNeZeroOfMulMem o x)).trans ((hL _ f z).symm.trans (e.symm ▸ ⟨fun h => inv_smul_smul t x ▸ algebraMapIdentity_12 t⁻¹ h, algebraMapIdentity_12 t⟩))
  have z1Impl : ∀ l, T.φ (W.ζ 1 l) = T.ι (m.z (ε.symm l)) / T.ι T.ν := fun l => by
    have := hζ (invFun o.mat (o.mat 1)) l
    rw [map_one] at this
    exact this.trans (by rw [← map_one o.mat, integrableGt]; simp)
  have wf : ∀ i, W.f i = δ (ε.symm i) ∘ m.z ∘ ε.symm := fun i => funext fun l => T.φ.injective ((map_div₀ _ _ _).trans (by
    rw [z1Impl, z1Impl, div_div_div_cancel_right₀ (valueNeZero_63 T.hNeInProof_2.1), Function.comp_apply, Function.comp_apply, hδ _ _ _ (m.z1Impl _), pow_one]))
  have mvPolynomialAddBound : ∀ i P, eval₂ W.κ (W.f i) P = δ (ε.symm i) (aeval (m.z ∘ ε.symm) (MvPolynomial.map κ P)) := fun i P => by
    rw [wf, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl
  have isUnitInProof : ∀ i, aeval (m.z ∘ ε.symm) (MvPolynomial.map κ (W.U i)) = N₂ * (a i).u ^ (k i + 1) := fun i => by
    rw [← eQImpl]; simp [W, hQ', mul_left_comm]
  have isWeightedHomogeneousIffFilter : ∀ i, W.h (W.i i) i 1 = N₂ * δ ((a i).I 0) (a i).u ^ (k i + 1) := fun i => (mvPolynomialAddBound _ _).trans (by
    rw [isUnitInProof, show W.i i = ε _ from rfl, ε.symm_apply_apply, map_mul, map_natCast, map_pow])
  have sl : ∀ i x, W.S i ≤ W.L (o.pr x) ↔ T.ev x (a i).u ≠ 0 := fun i x => ⟨fun h => valueNeZero_109 _ (hδ _) (u0 i) fun f p =>
    ⟨_, (sigmaInProof x f _).1 ⟨subalgebraLeftNeZeroOfMulMem o x, h ((R i).2.1 p), rfl⟩⟩, fun h => (R i).2.2.1 _ (fun f p => ((sigmaInProof x f _).2 (valInProof_2
      ((((pt T m _).1 _).2.1 x h).choose_spec.2 ⟨f, p⟩))).2.1) fun q _ => ((sigmaInProof x _ _).2 (valAlgebraMap ⊥ x q)).2.1⟩
  have polynomialInProof : ∀ i x (e : W.S i →+* ℂ), W.Pt (o.pr x) e → (a i).RelativeInequalityAt x (e.comp (Subring.inclusion (R i).2.1)) := fun i x e h => by
    obtain ⟨e', p⟩ := ((pt T m _).1 _).2.1 x ((sl i x).1 fun f p => (h ⟨f, p⟩).2.1)
    exact ⟨p.1, fun f => cIdentity_3 (valInProof_2 (p.2 f)) ((sigmaInProof x _ _).1 (h (Subring.inclusion (R i).2.1 f))) ▸ p.2 f⟩
  have un := fun i => isUnitInProof_26 (subInProof_6 (a i).tocontinuousOnFinsetSum (δ ((a i).I 0)) (κ ∘ γ)) n0
  have q1Impl : ∀ i, (W.P i).SubringLamCondition := fun i => mvPolynomialMinpolyIdentity (a i).ok.1 (fun e f => Subtype.ext ((hasImpl i e).2 f).symm) fun e e' f =>
    Subtype.ext (sub_eq_zero.1 (kl i ⁅(a i).d e, (a i).d e'⁆ f fun t => by
      rw [Derivation.commutator_apply, ((a i).ht t).2, ((a i).ht t).2]; split_ifs <;> simp))
  have q2Impl : ∀ i, subfieldInProof_2 s (W.S i) := fun i => ⟨isUnit_of_dvd_unit ((Nat.cast_two (R := W.S i)).symm.dvd.trans (Nat.cast_dvd_cast v2))
    (un i), isUnit_of_dvd_unit ((detBound _).dvd.trans ((Int.cast_dvd_cast _ _ (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 v3))).trans
      (Int.cast_natCast N₀).dvd)) (un i)⟩
  have q3Impl : ∀ i, IntegralAffineCharts.SubmoduleSubalgebraMonoConditionData (W.P i).t := fun i => by
    let := (Subring.inclusion (R i).2.1).toAlgebra
    have := subringInProof_25 i N₀ n0 v1
    exact algebraMapInProof_40 (B' := subringMvPolynomial (subInProof_6 (a i).tocontinuousOnFinsetSum (δ ((a i).I 0)) (κ ∘ γ)) N₀) gLePow (st i).1
  have q4Impl : IntegralAffineCharts.periodPair_4 o m ε W (.refl _) := ⟨⟨is, li, rfl⟩, algebraicNumbersEqAlgebraMap_2, sigmaInProof,
    fun g f => (congrArg (fun g => T.φ (π g f)) (integrableGt g)).trans (hπ g f), fun g l =>
      (congrArg (fun g => T.φ (ζ g l) * T.ι T.ν) (integrableGt g)).trans (by rw [hζ, div_mul_cancel₀ _ (valueNeZero_63 T.hNeInProof_2.1)])⟩
  have q5 : ∀ i, ∃ e, (W.U i).IsHomogeneous e := fun i => ⟨_, ((MvPolynomial.isHomogeneous_X _ _).mul
    (.prod _ _ (fun _ => 1) fun _ _ => MvPolynomial.isHomogeneous_X _ _)).mul (.of_map (f := κ) (j.injective.comp
      RingOfIntegers.coe_injective) ((congrArg (MvPolynomial.IsHomogeneous · _) (hQ' i)).mpr ((hQ i).C_mul _)))⟩
  have wz : ∀ i l, T.φ (W.f (W.i i) l) = T.ι (m.z (ε.symm l)) / T.ι (m.z ((a i).I 0)) := fun i l => by
    rw [wf, show W.i i = ε _ from rfl, ε.symm_apply_apply]
    exact (hδ _ _ _ (m.z1Impl _)).trans (by rw [pow_one])
  have q6 : SubgroupRangeCondition R₀ W := ⟨hLe_87, ξ, subgroupInProof_126, fun i => ⟨fun e => ⟨ε ((a i).I (e.cast (a i).hn).succ), T.φ.injective ((wz i _).trans (by
      rw [ε.symm_apply_apply]; exact ((congrArg T.φ (hasImpl i e).1).trans ((a i).ht e).1).symm))⟩,
    (Subring.inclusion (R i).2.1 ∘ ρ i) ∘ fun o => o.elim (.inl 0) fun l => .inr (some (ε.symm l)), by
      rintro (_ | l)
      exacts [T.φ.injective ((r1 i).trans (by rw [t0]; exact (algebraicNumbersEqAlgebraMap_2 _).symm)), T.φ.injective ((r2 i _).trans (wz i l).symm)],
    mvPolynomialInProof_633 _ (by
      let := (Subring.inclusion (R i).2.1).toAlgebra
      have := subringInProof_25 i N₀ n0 v1
      have := evalInProof i
      exact IsJacobsonRingMaxSizeTheory.fderivLeNonnegative R₀ N₀ s _ _ (subringMvPolynomial (subInProof_6 (a i).tocontinuousOnFinsetSum (δ ((a i).I 0)) (κ ∘ γ)) N₀) (ρ i) (a i).P (W.P i) 𝒬
        ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun e => ⟨rfl, rfl, fun f => Subtype.ext ((hasImpl i e).2 f).symm⟩⟩ (st i).2.2)⟩⟩
  refine ⟨W, .refl _, q6, q4Impl, fun _ =>
    ⟨⟨submoduleZMod_8, hKMembership_4, n0, fun f q e => congrArg (algebraMap AlgebraicNumbersImpl T.F) (Subtype.ext ((hj _).trans e.symm))⟩,
      fun i => ⟨?_, ?_, q5 i, A i, hA i, dvd_mul_right _ _⟩, fun B p i z => ⟨(a₀ + 1) * 2, M (B, i), b' (B, i), ?_⟩,
      fun i => ⟨q3Impl i, q1Impl i, q2Impl i, fun _ _ => rfl, fun κ' h => evalEtale κ' (q3Impl i)
        ((injectiveIff_4 κ' _ h fun e => (hasImpl i e).1).2 (algebraicIndependentElim i))⟩,
      fun i p e hp e0 F _ _ _ x h => ?_, fun i y e h => ?_, fun i y e₀ w h subringInProof_25 finsuppStrictBound => ?_, fun i i' d α h => ?_⟩⟩
  · rw [isWeightedHomogeneousIffFilter, wf, show W.i i = ε _ from rfl, ε.symm_apply_apply, ← Function.comp_assoc, ε.symm.surjective.range_comp, hN]
    exact ((R i).2.2.2.2 _ (u0 i)).trans (subringIdentity_3 n0 _ _ a₀)
  · rw [isWeightedHomogeneousIffFilter]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (hN.trans_ne (pow_ne_zero _ n0.ne'))) (pow_ne_zero _ ((map_ne_zero T.φ).1 (hδ _ _ _ (a i).hu.1 ▸ div_ne_zero
      (valueNeZero_63 (u0 i)) (pow_ne_zero _ (valueNeZero_63 ((BallDifferentiableOnCondition.subringClosure (a i).tocontinuousOnFinsetSum).2.choose_spec.2.2.2 (u0 i)))))))
  · have := congrArg (δ (ε.symm i)) (hb (B, i) p)
    rw [map_pow, map_prod, Finset.prod_insert_of_eq_one_if_notMem (f := fun l => δ (ε.symm i) (m.z (ε.symm l)))
      fun _ => (congrFun (wf i) i).symm.trans (div_self z)] at this
    rw [pow_mul, ← Nat.cast_pow, ← hN]
    simp only [mvPolynomialAddBound, map_mul, isUnitInProof, hb', MvPolynomial.aeval_C, map_natCast]
    rw [wf]
    refine (congrArg _ this).trans ?_
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring
  · have := Fact.mk hp
    obtain ⟨R₁, _, ι, g, y, h1, h2, h3, h4⟩ := (st i).2.1 p e hp (fun z => ((un i).map x).ne_zero ((map_natCast x _).trans
      ((CharP.cast_eq_zero_iff F p _).2 z))) e0 F (x.comp (Subring.inclusion (R i).2.1)) fun f => h _
    obtain ⟨R₂, _, ι', ψ, y', p1, p2, p3Impl, primrecGtPair⟩ := push _ ι h1 x y h3 (iterateFrobenius F p e) h h4
    exact ⟨R₂, _, ι', g.map ψ, y', p1, subsemiringDepIff.2 (p2 ▸ existsSubsemiringDepUnits h2 ψ), p3Impl, primrecGtPair⟩
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨f1, f2, f3Impl, -⟩ := (a i).fr x _ (polynomialInProof i x e h)
    refine ⟨f1.imp fun _ => subsemiringDepIff.2, fun g q => (f2 g (subsemiringDepIff.1 q).1).imp_right (· (subsemiringDepIff.1 q)), fun β q => ?_⟩
    have t : ∀ (β : memPts D.n) y, matrixInProof_3.algebraicIndependentEqZero (D := D) (D' := D) (matrixInProof_3.isAlgebraicIff β.1) y = arithmeticAction β y := fun β y =>
      congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
    have hm : ∀ β ∈ D.subMembership 3, D.Hom D (matrixInProof_3.isAlgebraicIff β.1) := fun β q => ⟨PureShimura.L.idealIdentityIdentity_3 (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg q), fun y p =>
      (congrArg (· ∈ D.X) (t β y)).mpr (AutomorphicForms.P.arithmeticActionMembership (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg q) p)⟩
    obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨1, one_pos, hm β q, _, hm _ (inv_mem q), (PureShimura.L.idealIdentityIdentity β).2, (PureShimura.L.idealIdentityIdentity β).1, by simp⟩
    have := f3Impl g ((matInProof_16.subMembership g).2 ⟨β, q, by simp [e]⟩)
    rw [o.eqv, e, t] at this
    exact (congrArg ((a i).E _ * ·) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)).trans this
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨e₁, h1⟩ := (a i).constantCoeffEqAlgebraMap x w (polynomialInProof i x _ h).1 subringInProof_25 finsuppStrictBound
    have : ∀ z, ∃ e : W.S i →+* ℂ, T.ev (o.sec (w z)) (a i).u ≠ 0 → W.Pt (o.pr (o.sec (w z))) e := fun z => by
      by_cases q : T.ev (o.sec (w z)) (a i).u ≠ 0
      exacts [⟨(W.ev _).comp (Subring.inclusion ((sl i _).2 q)), fun _ f => ⟨subalgebraLeftNeZeroOfMulMem o _, _, rfl⟩⟩, ⟨e₀, (absurd · q)⟩]
    choose e he using this
    refine ⟨e, (h1.eventually_nhds.and (Metric.ball_mem_nhds 0 one_pos)).mono fun z ⟨p, q⟩ => ?_⟩
    obtain ⟨p1, p2, p3Impl⟩ := p.self_of_nhds
    have t : ∀ f, (e · (Subring.inclusion (R i).2.1 f)) =ᶠ[𝓝 z] (e₁ · f) := fun f => p.mono fun z p =>
      cIdentity_3 ((polynomialInProof i _ _ (he z p.1.1)).2 f) (p.1.2 f)
    refine ⟨(o.sc _ (subringInProof_25.2.1 z q)).1 ▸ he z p1.1, fun f => ?_, fun u v => (p3Impl u v).congr_deriv
      (congrArg (fun M : FlipCondition s.N ℂ => (M * (a i).E (w z)) u v)
      (Finset.sum_congr rfl fun u _ => congrArg₂ _ (t _).deriv_eq.symm (Matrix.ext fun _ _ => (t _).self_of_nhds.symm)))⟩
    obtain ⟨f', t', e'⟩ := (R i).2.2.1 (Subring.map (W.S i).subtype
      { carrier := {f | DifferentiableAt ℂ (e · f) z}
        mul_mem' := fun p q => by simpa only [mem_setOf_eq, map_mul] using DifferentiableAt.fun_mul p q
        one_mem' := by simp
        add_mem' := fun p q => by simpa only [mem_setOf_eq, map_add] using DifferentiableAt.fun_add p q
        zero_mem' := by simp
        neg_mem' := fun p => by simpa only [mem_setOf_eq, map_neg] using DifferentiableAt.fun_neg p })
      (fun f u => ⟨_, (p2 ⟨f, u⟩).differentiableAt.congr_of_eventuallyEq (t _), rfl⟩) (fun c u => ⟨⟨_, u⟩,
        (differentiableAt_const (c : ℂ)).congr_of_eventuallyEq (p.mono fun z p =>
          cIdentity_3 ((sigmaInProof _ _ _).1 (he z p.1.1 ⟨_, u⟩)) (valAlgebraMap ⊥ _ c)), rfl⟩) f.2
    exact (congrArg (fun f => DifferentiableAt ℂ (e · f) z) (Subtype.ext e' : f' = f)).mp t'
  · obtain ⟨g, rfl⟩ := (o.inj.2 α).2 ⟨d, h⟩
    rw [show W.π (o.mat g) = algebraicNumbersOfBijective g from congrArg algebraicNumbersOfBijective (integrableGt g), show W.c i i' (o.mat g) = c i i' g from congrArg _ (integrableGt g)]
    refine ⟨⟨fun e => ⟨fun _ => rfl, fun f => (algebraicNumbersOfBijective g).symm.injective ?_⟩, (hc1 i i' g).lie, (hc1 i i' g).linearMapIff, (hc1 i i' g).flat,
      (hc1 i i' g).jac⟩, fun y p q q' => ?_⟩
    · refine (ch i' (.mk' (AddMonoidHom.mk' (fun f => (algebraicNumbersOfBijective g).symm ((a i).d e (algebraicNumbersOfBijective g f))) (by simp)).toIntLinearMap
        fun f f' => by simp) f).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun t _ => ((map_mul _ _ _).trans (congrArg₂ _
        (congrArg (fun z => (algebraicNumbersOfBijective g).symm ((a i).d e (algebraicNumbersOfBijective g z))) (hasImpl i' t).1) ((algebraicNumbersOfBijective g).symm_apply_apply _))).symm
    · obtain ⟨x, rfl⟩ := o.im.1.ge p
      rw [← o.eqv] at q' ⊢
      exact (hc2Impl i i' g x ((sl i x).1 q) ((sl i' _).1 q')).imp fun _ h => ⟨fun u v => (sigmaInProof _ _ _).2 (h.1 u v), h.2⟩

open ComplexityBounds (up le1Impl factorialBoundIdentity containsSpecialLinear_2 submoduleCompletionMonotoneIterate algebraMapIff_2 rBound_9 submoduleDet subringInProof_94 b2Impl) in
theorem containsSpecialLinearGenIdentity {F : ℕ → ℕ} (g : PureShimuraBounds.submoduleCompletion F) (pt : FamIsAlgClosedCondition) (vb : AlgebraicNumbersSubringCondition_2 F) (existsNumberFieldFinrank : ContainsSpecialLinearElimCard_3 F) (algebraMapInProof_10 : AlgebraMapLocalizationCondition F) (sl : SubsemiringDepAlgebraMapCondition F) : SubringFactorialCondition (casesZero F) :=
    fun T D o C₀ m matInProof_16 C ε R s l H ν 𝒬 E₀ is li smImpl sh coeffEqSign al => by
  classical
  have b : ContainsSpecialLinearImpl R := smImpl.2.1.1.1
  obtain ⟨ξ, d₀, d0, d1, genIdentity, el, cl, differentiableOnIdentity⟩ := existsNumberFieldFinrank (F R) (factorialBoundIdentity g b)
  have hKMembership_4 : C.ζ 3 ∈ M.existsSingle_2 (F R) := IntermediateField.subset_adjoin _ _ (AckLeAckLtAckRightTheory.subringMono al (le1Impl g R))
  obtain ⟨R₂, e2⟩ : ∃ x, F (F R) = x := ⟨_, rfl⟩
  obtain ⟨R₃, e3Impl⟩ : ∃ x, F R₂ = x := ⟨_, rfl⟩
  obtain ⟨R₄, e4⟩ : ∃ x, F R₃ = x := ⟨_, rfl⟩
  obtain ⟨R₅, e5⟩ : ∃ x, F R₄ = x := ⟨_, rfl⟩
  have l1 := le1Impl g R
  have l2Impl := (le1Impl g _).trans_eq e2
  have expLeNorm := (le1Impl g _).trans_eq e3Impl
  have logLeMul := (le1Impl g _).trans_eq e4
  have addBound_3 := (le1Impl g _).trans_eq e5
  have addLePow_2 : R₅.factorial ≤ F R₅ := (AckLeAckLtAckRightTheory.isUnitFactorial _).trans (submoduleCompletionMonotoneIterate g (b.trans (by omega)) (k := 1))
  have powerSeriesCardLe : F (F R₅) ≤ casesZero F R := by rw [← e5, ← e4, ← e3Impl, ← e2]; exact ComplexityBounds.up g R 7 99
  have argumentInProof_5 := le1Impl g R₅
  have dimInProof_3 := le1Impl g (F R₅)
  have detBound : |(isKillingDistinct s.L ℤ).det| ≤ R₄ := by
    rw [← e4, ← e3Impl, ← e2]
    exact rBound_9 (submoduleDet g (containsSpecialLinear_2 g b 3) (((Fintype.card_fin _).trans_le sh.sz.1.1).trans (ComplexityBounds.up g R 0 3)) (subringInProof_94 g ⟨b, sh.sz.1⟩))
  have mvPolynomialInProof := Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det (R := ℚ) (isKillingDistinct s.L ℤ)).trans_ne (sh.hasFDerivAtIdentity.1 ▸ sh.hasFDerivAtIdentity.2.1.isKillingDistinct)))
  have hZModIdentity_8 : 2 ≤ R := b2Impl b
  rw [e2] at d1 genIdentity el differentiableOnIdentity
  refine ⟨F R, by omega, R₅.factorial, by omega, l1, R₅.factorial_pos, Nat.factorial_dvd_factorial (by omega), ?_⟩
  have submoduleZMod_8 : FiniteDimensional ℚ (M.existsSingle_2 (F R)) := (congrArg (fun E : IntegralAffineCharts.dualNumber => FiniteDimensional ℚ E) genIdentity.2).mpr
    (IntermediateField.adjoin.finiteDimensional (map_isIntegral_int (algebraMap (M.existsSingle_2 (F R)) ℂ) (RingOfIntegers.isIntegral_coe ξ)).tower_top)
  obtain ⟨j, hj⟩ : ∃ j : (M.existsSingle_2 (F R)) →+* AlgebraicNumbersImpl, ∀ a, (j a).1 = a :=
    ⟨(IntermediateField.inclusion (le_algebraicClosure ℚ ℂ (M.existsSingle_2 (F R)))).toRingHom, fun _ => rfl⟩
  have hAlgebraMapEqExistsSingle : algebraMap AlgebraicNumbersImpl ℂ ∘ ![j ξ, (d₀ : AlgebraicNumbersImpl)⁻¹] = ![((ξ : (M.existsSingle_2 (F R))) : ℂ), (d₀ : ℂ)⁻¹] :=
    funext (Fin.forall_fin_two.2 ⟨hj _, (map_inv₀ (algebraMap AlgebraicNumbersImpl ℂ) _).trans (congrArg _ (map_natCast _ d₀))⟩)
  have existsIdealMemSpanSingletonSelf : ∀ z : AlgebraicNumbersImpl, IsAlgebraicSubringCondition (F R) z → AnalyticOnNhdBallMapsToKroneckerData R₂ ![j ξ, (d₀ : AlgebraicNumbersImpl)⁻¹] z := fun z h =>
    coeffMembershipIdentity_6 (algebraMap AlgebraicNumbersImpl ℂ) (RingHom.injective _) (by rw [hAlgebraMapEqExistsSingle]; exact el _ (algebraMapIff_2 _ h))
  obtain ⟨r, a, -, hk, evalEqFderiv, pd⟩ := vb T D o C₀ m matInProof_16 R s l H ν 𝒬 E₀ R₂ _ smImpl sh coeffEqSign l2Impl (Fin.forall_fin_two.2
    ⟨algebraMapIff_2 (j.comp (algebraMap (𝓞 (M.existsSingle_2 (F R))) (M.existsSingle_2 (F R)))) genIdentity.1, AckLeAckLtAckRightTheory.subringFderivIdentity (by
      simpa using AckLeAckLtAckRightTheory.subringInProof_14 (K := AlgebraicNumbersImpl) (c := d₀) (R := R₂) (by simpa using d1) (by omega))⟩) existsIdealMemSpanSingletonSelf
  choose cs ρ pd r1 r2 using pd
  rw [e3Impl] at pd
  let e := (Fintype.equivFin {j // (a j).u ≠ 0}).symm
  obtain ⟨W, ψ, h1, h2, h3⟩ := sMemEval pt matInProof_16 is li (fun j => a (e j)) (fun j => (e j).2) (fun _ _ => hk _ _) submoduleZMod_8 j hj hKMembership_4
    (N' := R₄.factorial) (R₀ := casesZero F R) (ϑ := ![j ξ, (d₀ : AlgebraicNumbersImpl)⁻¹]) d0 R₅.factorial_pos (Nat.dvd_factorial d0 (by omega))
    (Nat.dvd_factorial two_pos (by omega)) (Nat.dvd_factorial mvPolynomialInProof ((Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le detBound)).trans addBound_3))
    (Nat.factorial_dvd_factorial addBound_3) rfl rfl (fun i => cs _) rfl (fun c => aMemRange_2 (algebraMap AlgebraicNumbersImpl ℂ) (RingHom.injective _) (by
      rw [hAlgebraMapEqExistsSingle, show algebraMap AlgebraicNumbersImpl ℂ (j c) = _ from hj _]
      refine Subring.closure_mono ?_ (cl c)
      rintro _ (rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩])) (fun c p => by
      obtain ⟨k, b, b1Impl, b2Impl⟩ := evalEqFderiv c p
      exact ⟨k, fun j => b (e j), fun j => fMemAdjoin (fun z h => aMemSubring (existsIdealMemSpanSingletonSelf z h)) (b1Impl _), b2Impl.trans (Fintype.sum_of_injective
        (fun j => (e j).1) (Subtype.val_injective.comp e.injective) _ _ (fun j q => mul_eq_zero_of_right _
          (not_not.1 fun z => q ⟨e.symm ⟨j, z⟩, by simp⟩)) fun _ => rfl).symm⟩) (fun i => ρ (e i)) (fun i => r1 _ 0) (fun i => r2 _)
    (smImpl.2.1.1.2.2.2.2.1.trans (by omega)) ⟨AckLeAckLtAckRightTheory.subringMono genIdentity.1 (by omega), genIdentity.2⟩ (fun i => IsJacobsonRingMaxSizeTheory.arithmeticEqMvPolynomial (pd _).1) fun i N inlInr_2 ez iso => by
      have e1 := algebraMapInProof_10 R₃ _ _ (ρ (e i)) (b.trans (by omega)) (pd _).1 _ _ N (fun b => ((pd _).2.1 b).1) inlInr_2 ez
      rw [e4] at e1
      have := sl R₄ _ _ (ρ (e i)) (b.trans (by omega)) (matrixInProof_591 logLeMul (pd _).1) s l H ν 𝒬 _ (ofNatLeOut (by omega) sh) (a (e i)).ok.1
        (matrixInProof_648 logLeMul (pd _)) iso e1 _ R₅.factorial_pos (by rw [e5])
      exact ⟨e1, this.1, matrixInProof_630 ((g.mono addLePow_2).trans powerSeriesCardLe) this.2⟩
  exact ⟨W, ψ, h1, h2, fun p v hp n => differentiableOnIdentity p hp (not_le.1 fun h => n (hp.dvd_factorial.2 (by omega))) v.V v.lt, h3⟩

end PureShimura.IntegralLieConnections.BallDifferentiableOnCondition.N
