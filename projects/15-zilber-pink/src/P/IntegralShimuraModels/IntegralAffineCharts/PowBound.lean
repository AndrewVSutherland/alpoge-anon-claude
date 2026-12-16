import P.IntegralShimuraModels.IntegralAffineCharts.SubringImageEquivalence
import P.IntegralShimuraModels.IntegralAffineCharts.Order
import P.IntegralShimuraModels.IntegralAffineCharts.ExistsMinimalPrimesLeZariskisMainProperty

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.hMap_16
open NumberField PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData submoduleZMod_5 Subring PureShimura.distLeAdd.T IsLocalRing

theorem aevalIdentity_150 {K : Type} [Field K] [NumberField K] (U : ValuationSubring K) (h : U ≠ ⊤) {x : K} (m : x ∈ U) :
    ∃ a s : 𝓞 K, (s : K) ≠ 0 ∧ (s : K)⁻¹ ∈ U ∧ x = a / s := by
  set f : 𝓞 K →+* U := (algebraMap _ K).codRestrict U.toSubring fun a => fMemO (R := ℤ) a.2 U fun n => by simp
  have natDegreeBound : ∀ s, s ∉ (maximalIdeal U).comap f → (algebraMap _ K s)⁻¹ ∈ U := fun s hs => (U.valuation_le_one_iff _).mp (by
    rw [map_inv₀, show U.valuation (algebraMap _ K s) = 1 from (U.valuation_eq_one_iff (f s)).mp (of_not_not hs), inv_one])
  have ne : (maximalIdeal U).comap f ≠ ⊥ := fun e => h <| eq_top_iff.mpr fun x _ => by
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
    rw [div_eq_mul_inv]; exact mul_mem (f a).2 (natDegreeBound s fun m => nonZeroDivisors.ne_zero hs (e.le m))
  let P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨_, inferInstance, ne⟩
  obtain ⟨a, s, hs, rfl⟩ := (ValuationSubring.eq_of_le_of_ne_top (P.valuationSubringAtPrime K)
    (by rintro x ⟨a, s, hs, rfl⟩; exact mul_mem (f a).2 (natDegreeBound s hs)) h).ge m
  exact ⟨a, s, fun e => hs (by rw [show s = 0 from Subtype.ext e]; exact zero_mem _), natDegreeBound s hs, (div_eq_mul_inv _ _).symm⟩
theorem valuationStrictBound_4 {O A : Type} (K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    [Algebra K ℂ] (V : ValuationSubring ℂ) [CommRing A] [IsDomain A] [Algebra O A] [Algebra.FiniteType O A] {g : O →+* ℂ}
    (j : Function.Injective g) (u : ∀ a, g a ∈ V) (w : ∀ a ∈ maximalIdeal O, V.valuation (g a) < 1) (i : Function.Injective (algebraMap O A))
    {I : Ideal A} (n : I ≠ ⊤) : ∃ x : A →+* ℂ, (∀ a ∈ I, x a = 0) ∨
      (∀ o, x (algebraMap O A o) = g o) ∧ ∀ a, x a ∈ V ∧ (a ∈ I → V.valuation (x a) < 1) := by
  obtain ⟨m, hm, l⟩ := I.exists_le_maximal n
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  by_cases c : algebraMap O A π ∈ m
  · let _ := g.toAlgebra
    have : FaithfulSMul O ℂ := (faithfulSMul_iff_algebraMap_injective ..).mpr j
    obtain ⟨x, -, hx⟩ := distLeAdd.T.lift V u w hπ m c ⊥ bot_le fun h => hπ.ne_zero (i (h.trans (map_zero _).symm))
    exact ⟨x, .inr ⟨x.commutes, fun a => ⟨(hx a).1, fun h => (hx a).2.2.2 (l h)⟩⟩⟩
  obtain ⟨x, h⟩ := onePoint_9 (O := O) K m fun o h => by_contra fun z => by
    obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible z hπ
    rw [map_mul, map_pow, Ideal.unit_mul_mem_iff_mem _ (u.isUnit.map _)] at h
    exact c (hm.isPrime.mem_of_pow_mem _ h)
  exact ⟨x, .inl fun a u => h a (l u)⟩

variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {W : DetIdentityAlgAlgebraicNumbersToData D C s K} {y : MatrixMvPolynomialCondition D.n ℝ} {S S' T : Subring W.F} {O O' : Subring ℂ}
  {L M M' d l N : ℕ} {α : FlipCondition D.n ℚ} {i i' : Fin (C.r 3)} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l}
theorem subringDistinct_2 (o : W.submoduleInProof_28 O M i S) : ∃ h, ∃ m : h ∈ W.toSubringIff (W.Z ⊤ i), h ∈ W.subringInProof M ∧ h ≠ 0 ∧ h⁻¹ ∈ W.toSubringIff (S ⊔ coeffEqSupport W.F ⊤) ∧ S ≤ subringInProof_25 _ h m := by
  obtain ⟨-, -, h, a, b, c, e⟩ := o
  obtain ⟨n, u⟩ := e 1 (one_mem _)
  exact ⟨h, sBoundIsIntegralLe (supLeSupRightIsFormLe le_top) (IsIntegral.of_pow n.succ_pos (mul_one (h ^ (n + 1)) ▸ u)), a, b,
    sBoundIsIntegralLe (sup_le_sup_left (algebraicNumbersAlgebraMapLe le_top) _) c, fun x m => let ⟨n, u⟩ := e x m; ⟨_, sBoundIsIntegralLe (supLeSupRightIsFormLe le_top) u⟩⟩
theorem comapBound_9 (h : coeffEqSupport W.F O ≤ T) : coeffEqSupport W.F O ≤ T.comap (W.π α : W.F →+* W.F) :=
  powLeAdd_2 fun c m => h (((W.π α).commutes c).symm ▸ supportedMembership m :)
variable (A : W.FinFiniteDimensionalAlgebraicData H N)
include A
theorem submoduleInProof_499 (k : DenEqvCondition D D d α) (o : W.submoduleInProof_28 O M i S) (o' : W.submoduleInProof_28 O' M' i' S') (n : W.ζ 1 i ≠ 0) (n' : W.ζ 1 i' ≠ 0) (f' : ∀ l, W.f i' l ∈ S')
    (hL : PrimesPminLogPminData L) (e : M ∣ L) (e' : M' * d ^ 2 ∣ L) (r : S ≤ T) (r' : W.pS α S' ≤ T) (v : T ≤ W.subringInProof L)
    (w : T ≤ W.toSubringIff (S ⊔ W.pS α S' ⊔ coeffEqSupport W.F ⊤)) : W.submoduleInProof_28 ⊤ L i T := by
  obtain ⟨h, m, hl, h0, hi, ha⟩ := subringDistinct_2 o
  obtain ⟨g, m', existsCastSubmatrix, g0Impl, gi, ga⟩ := subringDistinct_2 o'
  have z := A.valueNeZero_96 k n'
  have hSubringIdentityDistinct := div_ne_zero z n
  have finiteIndexInProof_18 := (A.val d α k i i').1
  have inlIdentity_73 := subringBound_3 ((mul_dvd_mul_right o'.1.2 _).trans e') (A.subringMembership_28 k i i')
  have psImpl : ∀ a ∈ W.toSubringIff (S' ⊔ coeffEqSupport W.F ⊤), W.π α a ∈ W.toSubringIff (T ⊔ coeffEqSupport W.F ⊤) := fun a => isIntegralSubringMem (W.π α : W.F →+* W.F) fun _ t => sBound_4
    (sup_le (map_le_iff_le_comap.1 (r'.trans le_sup_left)) (comapBound_9 le_sup_right) t)
  have hSBoundIdentity := psImpl _ (sBoundIsIntegralLe (sBound_2 le_sup_right fun l => le_sup_left (a := S') (f' l)) (A.val d _ (addIff k) i' i).1)
  rw [(A.castGtDistinct d α d _ k (addIff k)).1, mulEqOne_2 k, ← inv_div] at hSBoundIdentity
  have primrecGtEncode : ∀ a ∈ W.toSubringIff (W.Z ⊤ i'), W.π α a ∈ subringInProof_25 _ _ finiteIndexInProof_18 := fun a u => subringBound_7 finiteIndexInProof_18 le_rfl (isIntegralSubringMem (W.π α : W.F →+* W.F) (fun _ t => sBound_4
    (sBound_2 (comapBound_9 ((le_sup_left.trans sBound_4).trans (sLeSubring finiteIndexInProof_18))) (fun l => ⟨1, by
      convert (A.val d α k i l).1 using 1
      rw [RingHom.coe_coe, A.oneMulSubringEq k]; field_simp⟩) t)) u)
  generalize W.ζ α i' / W.ζ 1 i = ω at *
  obtain ⟨t, idealIdentity⟩ := primrecGtEncode g m'
  have EvalEvalCondition : W.π α g ≠ 0 := (map_ne_zero _).2 g0Impl
  have MvPolynomialIsHomogeneousCondition := mul_mem m (mul_mem finiteIndexInProof_18 idealIdentity)
  have lieLeNorm : ∀ x, x ≠ 0 → ∀ b ∈ W.toSubringIff (W.Z ⊤ i), h * (ω * (ω ^ t * W.π α g)) = b * x → x⁻¹ ∈ subringInProof_25 _ _ MvPolynomialIsHomogeneousCondition := fun x x0 b u q =>
    ⟨1, by rwa [pow_one, q, mul_inv_cancel_right₀ x0]⟩
  refine ⟨hL, v, _, mul_mem (subringBound_3 e hl) (mul_mem inlIdentity_73 (mul_mem (pow_mem inlIdentity_73 t) (subringBound_3 e' (A.subringMembership_16 k existsCastSubmatrix)))), by simp [*], ?_, fun a u => ?_⟩
  · rw [mul_inv, mul_inv, mul_inv, ← inv_pow, ← map_inv₀]
    exact mul_mem (sBoundIsIntegralLe (sup_le_sup_right r _) hi) (mul_mem hSBoundIdentity (mul_mem (pow_mem hSBoundIdentity t) (psImpl _ gi)))
  obtain ⟨q, u⟩ := subringBound_7 MvPolynomialIsHomogeneousCondition (sup_le (sup_le (ha.trans (subringBound m h0 (sLeSubring MvPolynomialIsHomogeneousCondition) (lieLeNorm h h0 _ (mul_mem finiteIndexInProof_18 idealIdentity) (mul_comm _ _)))) (by
    rintro _ ⟨b, u, rfl⟩
    obtain ⟨q, u⟩ := ga u
    convert mul_mem (pow_mem (lieLeNorm _ EvalEvalCondition _ (mul_mem m (mul_mem finiteIndexInProof_18 (pow_mem finiteIndexInProof_18 t))) (by ring)) q)
      (subringBound finiteIndexInProof_18 hSubringIdentityDistinct (sLeSubring MvPolynomialIsHomogeneousCondition) (lieLeNorm ω hSubringIdentityDistinct _ (mul_mem m idealIdentity) (by ring)) (primrecGtEncode _ u)) using 1
    rw [map_mul, map_pow, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ EvalEvalCondition), RingHom.coe_coe]))
    ((le_sup_left.trans sBound_4).trans (sLeSubring MvPolynomialIsHomogeneousCondition))) (w u)
  exact ⟨q, by rw [pow_succ', mul_assoc]; exact mul_mem MvPolynomialIsHomogeneousCondition u⟩
theorem valueNeZero_257 (m : y ∈ D.X) (n : W.ζ 1 i ≠ 0) (h : ∀ l, W.f i l ∈ W.L y) : C.θ 3 y i ≠ 0 := fun e => by
  obtain ⟨j, z⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
  exact (A.subringInProof_66 m z i).evalIffFilter (div_ne_zero n ((A.reg y m j).1 z).1) (by rw [DetIdentityAlgAlgebraicNumbersToData.f, inv_div]; exact h j) (by rw [e, zero_div])
omit A

theorem powBoundInProof_141 (pt : SubmoduleCondition_6) (matrixEqExp : PtsCardCarrierCondition) : SubringValuationSubringCondition := fun D C s K W _ H N A p _ v P j d α Q G w k le hG F _ O z mulKroneckerMul hSmulMemIdentity_2 ⟨l₁, n₁⟩ => by
  have := Nonempty.intro l₁
  obtain ⟨l₀, valuationBound⟩ := Finite.exists_max fun l => O.valuation (z (G l))
  have n₀ : z (G l₀) ≠ 0 := fun e => n₁ (by simpa [e] using valuationBound l₁)
  have i0 : ∀ l, O.valuation (z (G l) / z (G l₀)) ≤ 1 := fun l => by rw [map_div₀]; exact div_le_one_of_le₀ (valuationBound l) zero_le
  suffices h : ∃ T ∈ C.𝒯 3, ∀ l ∈ T, ¬ O.valuation (z (G l) / z (G l₀)) < 1 from h.imp fun T h => ⟨h.1, fun l m =>
    have e := (i0 l).eq_of_not_lt (h.2 l m)
    ⟨fun u => by simp [u] at e, fun l' => (O.valuation_le_one_iff _).1 (by
      rw [← div_div_div_cancel_right₀ n₀, map_div₀, e, div_one]; exact i0 l')⟩⟩
  obtain ⟨Q', z', hz⟩ := existsSubring_8 z
  have mem : ∀ b c : Q, z c ≠ 0 → z b / z c ∈ O → b.1 / c.1 ∈ (O.toSubring.comap z').map Q'.subtype := fun b c n u =>
    let ⟨h, e⟩ := hz b c n; ⟨⟨_, h⟩, mem_comap.2 (e ▸ u), rfl⟩
  have := A.fin.1
  have : NumberField K := {}
  let q : K →+* AlgebraicNumbersImpl := (algebraMap K ℂ).codRestrict AlgebraicNumbersImpl fun a => mem_algebraicClosure_iff.2 (isAlgebraicInProof_48 A a.2)
  let κ := (algebraMap AlgebraicNumbersImpl W.F).comp q
  have hκ : ∀ a : 𝓞 K, κ a = W.κ a := fun a => (A.fin.2.2.2 a _ rfl).symm
  let U := v.V.comap (algebraMap K ℂ)
  have iU : ∀ a : 𝓞 K, (a : K) ∈ U := fun a => fMemO (R := ℤ) a.2 U fun n => by simp
  have instIsUltrametricDistMatrix : U ≠ ⊤ := fun e => (U.mem_nonunits_iff_or.mp ((comapIffValuation_12 v.V _ (p : K)).mpr (by simpa using v.lt))).elim
    (Nat.cast_ne_zero.mpr P.pr.1.ne_zero) (· (e.ge trivial))
  have := isDiscreteValuationRingNeTop U instIsUltrametricDistMatrix
  let _ : Algebra U W.F := (κ.comp U.subtype).toAlgebra
  let E : Option (_ ⊕ _) → W.F := fun o => o.elim (W.h (W.i j) j 1)⁻¹ (Sum.elim (W.f (W.i j)) fun l => W.π α (W.f l₀ l))
  let B := Algebra.adjoin U (Set.range E)
  have : Algebra.FiniteType U B := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range E, rfl⟩)
  have eB : ∀ o, E o ∈ B.toSubring := fun o => Algebra.subset_adjoin ⟨o, rfl⟩
  have Bl : ∀ T, (∀ o : U, κ o ∈ T) → W.S j ≤ T → (∀ l, W.π α (W.f l₀ l) ∈ T) → B.toSubring ≤ T := fun T a b c => by
    rw [Algebra.adjoin_eq_ring_closure]
    refine closure_le.2 (Set.union_subset (Set.range_subset_iff.2 a) ?_)
    rintro _ ⟨_ | l | l, rfl⟩
    exacts [b (A.setoidBound.1 le_rfl).2.2, b (A.setoidBoundLeRflMem_2 l), c l]
  have MatrixEncardCondition : W.S j ≤ B.toSubring := A.setoidBound.2 ⟨⟨fun a => hκ a ▸ B.algebraMap_mem ⟨a, iU a⟩, fun l => eB (some (.inl l))⟩, by
    have := B.algebraMap_mem ⟨(N : K)⁻¹, (v.V.valuation_le_one_iff _).1 (by simp [valuationEqOne_53 P])⟩
    rwa [show algebraMap U W.F _ = κ (N : K)⁻¹ from rfl, map_inv₀, map_natCast] at this, eB none⟩
  have EvalEvalCondition : (G l₀).1 ≠ 0 := fun e => n₀ (by rw [show G l₀ = 0 from Subtype.ext e, map_zero])
  have g : ∀ l, W.π α (W.f l₀ l) = (G l).1 / (G l₀).1 := fun l => by
    rw [A.oneMulSubringEq k, hG, hG, mul_div_mul_left _ _ (left_ne_zero_of_mul (hG l₀ ▸ EvalEvalCondition))]
  have naturalInProof_46 : W.ζ 1 l₀ ≠ 0 := fun e => by simpa [DetIdentityAlgAlgebraicNumbersToData.f, e, EvalEvalCondition] using g l₀
  have hPowEqLeMulOfOneLeLeft := Bl _ (fun o => by
    obtain ⟨a, b, b0Impl, bi, e⟩ := aevalIdentity_150 U instIsUltrametricDistMatrix o.2
    have u := hSmulMemIdentity_2 ⟨_, le (A.setoidBoundLeRflMem b)⟩ b rfl ((v.V.valuation_eq_one_iff ⟨_, iU b⟩).1 (.of_mul_eq_one ⟨_, bi⟩ (Subtype.ext
      ((map_mul (algebraMap K ℂ) _ _).symm.trans (by rw [mul_inv_cancel₀ b0Impl]; rfl)))))
    rw [e, map_div₀, hκ, hκ]
    exact mem ⟨_, le (A.setoidBoundLeRflMem a)⟩ ⟨_, le (A.setoidBoundLeRflMem b)⟩ (fun e => by simp [e] at u) ((O.valuation_le_one_iff _).1 (by
      rw [map_div₀, u, div_one]; exact (O.valuation_le_one_iff _).2 (mulKroneckerMul _ (A.setoidBoundLeRflMem a)))))
    (fun a m => div_one a ▸ mem ⟨a, le m⟩ 1 (by simp) (by simpa using mulKroneckerMul ⟨a, le m⟩ m))
    fun l => g l ▸ mem _ _ n₀ ((O.valuation_le_one_iff _).1 (i0 l))
  have basisDim : B.toSubring ≤ Q' := fun a m => let ⟨b, _, e⟩ := hPowEqLeMulOfOneLeLeft m; e ▸ b.2
  let r : B →+* O := (z'.comp (inclusion basisDim)).codRestrict O fun a =>
    let ⟨b, u, e⟩ := hPowEqLeMulOfOneLeLeft a.2; (congrArg z' (Subtype.ext e : b = inclusion basisDim a) ▸ mem_comap.1 u :)
  have hInrIdentity_17 : ∀ l, O.valuation (z (G l) / z (G l₀)) < 1 → (⟨_, eB (some (.inr l))⟩ : B) ∈ (maximalIdeal O).comap r := fun l h =>
    (O.valuation_lt_one_iff _).2 ((congrArg O.valuation ((congrArg z' (Subtype.ext (g l))).trans (hz _ _ n₀).snd)).trans_lt h)
  obtain ⟨x, hx⟩ := valuationStrictBound_4 (O := U) (A := B) K v.V (g := (algebraMap K ℂ).comp U.subtype) ((algebraMap K ℂ).injective.comp Subtype.val_injective)
    (fun a => a.2) (fun a h => (comapIffValuation_12 v.V _ a.1).mp ((U.valuation_lt_one_iff a).mp h)) (fun _ _ h => Subtype.ext (κ.injective (congrArg Subtype.val h)))
    (Ideal.comap_ne_top r (maximalIdeal.isMaximal O).ne_top)
  obtain ⟨σ, y, hy⟩ := (pt D C s K W _ H N A j).1 ⊤ (3 * d ^ 2) B.toSubring x MatrixEncardCondition (submoduleInProof_499 A k (subringInProof_155 A P).idealMembership_2 (O' := ⊤)
    (S' := closure (Set.range (W.f l₀))) ⟨valuationSubringLePow, closure_le.2 (Set.range_subset_iff.2 (A.subringMembership_39 dvd_rfl _)), 1, one_mem _, one_ne_zero,
      by rw [inv_one]; exact one_mem _, fun a m => ⟨0, by rw [one_pow, one_mul]; exact sBound_4 (le_sup_right (a := coeffEqSupport W.F ⊤) m)⟩⟩ (A.valueNeZero_12 j) naturalInProof_46
    (fun l => Subring.subset_closure ⟨l, rfl⟩) ⟨by have := k.1; positivity, dvd_mul_right _ _⟩ (dvd_mul_right _ _) dvd_rfl MatrixEncardCondition
    (map_le_iff_le_comap.2 (closure_le.2 (Set.range_subset_iff.2 fun l => eB (some (.inr l)))))
    (Bl _ (fun o => subringBound_10 (supportedMembership (O := ⊤) trivial)) (A.subringBound_2 (dvd_mul_right _ _)) fun l => A.subringMembership_16 k (A.subringMembership_39 dvd_rfl _ l))
    ((Bl _ (fun o => le_sup_right (b := coeffEqSupport W.F ⊤) (supportedMembership trivial)) (le_sup_left.trans le_sup_left) fun l =>
      (le_sup_right.trans le_sup_left : W.pS α _ ≤ _) ⟨_, Subring.subset_closure (Set.mem_range_self l), rfl⟩).trans sBound_4))
  have m := memPtsSubMembershipMem k hy.zModIff
  have ev := fun l => (A.pull d α k y hy.zModIff _ _).1 (hy ⟨_, eB (some (.inr l))⟩)
  have t0 := valueNeZero_257 A m naturalInProof_46 fun l => (ev l).zModIff
  have mulIdentity_50 : ∀ l, x ⟨_, eB (some (.inr l))⟩ = σ (_ / _) := fun l => σ.symm_apply_eq.1 ((ev l).toPIdentity (A.subringInProof_66 m t0 l))
  obtain hx | ⟨algebraMapRatFunc, hx⟩ := hx
  · obtain ⟨T, hT, u⟩ := (C.base 3 three_pos dvd_rfl).1.model.aevalIdentity_3 _ m
    exact ⟨T, hT, fun l a b => u (Finset.prod_eq_zero a (by simpa [t0] using (mulIdentity_50 l).symm.trans (hx _ (hInrIdentity_17 l b))))⟩
  have fx : ∀ o : U, σ o.1 = o.1 := fun o =>
    (σ.symm_apply_eq.1 ((hy ⟨_, B.algebraMap_mem o⟩).toPIdentity (A.algebraMapMemSubring hy.zModIff (q o)))).symm.trans (algebraMapRatFunc o)
  have fx : submoduleMatrix_2 K σ := fun a u => (U.mem_or_inv_mem ⟨a, u⟩).elim (fun h => fx ⟨_, h⟩) fun h =>
    inv_injective ((map_inv₀ σ a).symm.trans (fx ⟨_, h⟩))
  obtain ⟨y', u, mk, -⟩ := existsIsIntegralCoreCondition A fx hy.zModIff
  obtain ⟨Ψ, t⟩ := A.act σ y y' u fx mk
  obtain ⟨ε, hε⟩ := existsOneMemInclusion (S := W.S j) (y := y') v fun a b => ⟨_, (hx ⟨a, MatrixEncardCondition b⟩).1, by
    have := (t.lv 3 valuationSubringLePow a).2 (A.subringBound_2 dvd_rfl b) y y' u _ mk expSym_3 (hy ⟨a, MatrixEncardCondition b⟩)
    rw [show Ψ a = a from toRingHomBound A fx t b] at this
    exact σ.apply_symm_apply (x _) ▸ this⟩
  obtain ⟨_, u', mk', cg⟩ := existsIsIntegralCoreCondition A fx m
  obtain ⟨β, hAddBoundIdentity, -, rfl⟩ := (matrixEqExp D C σ d α y y' u k mk).1 _ u' mk'
  obtain ⟨i, -, -, hvImpl, T, hT, hu⟩ := P.valuationLePow d β y' hAddBoundIdentity ⟨_, A.subMemSubmodule hε⟩
  obtain ⟨-, -, c, c0, e⟩ := (C.ex 3 σ three_pos dvd_rfl (fx _ A.fin.2.1)).2 _ _ _ mk' cg
  refine ⟨T, hT, fun l a b => (hu l a).not_lt (((map_mul _ _ _).trans_le (mul_le_of_le_one_right'
    ((v.V.valuation_le_one_iff _).2 (hvImpl l₀)))).trans_lt ((hx _).2 (hInrIdentity_17 l b)) |>.trans_eq' (congrArg _ ?_))⟩
  have := (map_ne_zero σ).2 t0
  rw [mulIdentity_50, congrFun e l, congrFun e l₀, map_div₀, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

end PureShimura.IntegralAffineCharts.hMap_16
