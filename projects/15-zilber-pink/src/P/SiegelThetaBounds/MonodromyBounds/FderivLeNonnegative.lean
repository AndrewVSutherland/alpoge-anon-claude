import P.SiegelThetaBounds.MonodromyBounds.CanonicalHeights
import P.SiegelThetaBounds.MonodromyBounds.FderivLeNonnegative2

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.TowEqFalseIffTheory
section
open MvPolynomial PureShimura.H.SubringClassBasTheory PureShimura.H.PowFstPowSndTheory PureShimura.Dt SiegelModularVarieties.IntegralClosureBounds
open SiegelModularVarieties.F (totalDegreeEqAeval)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {ζ : ℂ} {m m' l Y n : ℕ} {K L F : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
  [Field F] [CharZero F] [IsAlgClosed F] {Λ : Ls C ζ m l Y} {I : CardZModCondition C m'} {p : MatrixMvPolynomialCondition D.n ℝ} {Ψ matrixMvPolynomial_41 : Finset K} {t : Fin n → K}
  {N e M ν : ℕ} {a : K → ℕ} {i : K →+* L} {J : L →+* ℂ} {T : Fin 1 ⊕ Fin n → L} {u : Option (Fin (C.r 3)) → L} {V : Λ.A → L}
  {s : K → Fin m'} {s' : Fin n → Fin m'} {b : Option (Fin (C.r 3)) → K}

theorem mvPolynomialInProof_2.valuationBound (S : mvPolynomialInProof_2 Λ I.c₀ p Ψ t N e M ν a i J T u V) (uniformPoints_3 : SubringSpanBoundCondition) (powDvdIdeal : ForAllDataIsLocalRingCondition) (pu : ForAllDataValuationSubringCondition) (algebraicIndependent : PureShimura.N.ValueGroupValuationSubringCondition)
    {x} {k : snocLast} [NumberField k] {y : Fin m' → k} {v} {P NF j : ℕ} (loc : RelativeInequalityAt I ζ x fun i => y i)
    (aevalIff_3 : MixedShimura.TwoNegPosLieSubalgebraData C (x false) v) (lp : l.Prime) (z0 : (y I.z : ℂ) ≠ 0) {O : ValuationSubring ℂ} (derivationGtGt : ∀ i, (y i : ℂ) ∈ O)
    (primrecSucc : ∀ ψ ∈ Ψ, a ψ ≤ P ∧ O.valuation (y (s ψ)) = O.valuation (y I.z) ^ a ψ) {π : k} (hValuationLtOne_5 : O.valuation π < 1)
    (valuationBound : ∀ z ∈ k, O.valuation z < 1 → O.valuation z ≤ O.valuation π) (evalIff_4 : O.valuation (y I.z) = O.valuation π ^ j) (valuationEqMatrix : ¬ l ∣ j)
    (fr : ∀ O : ValuationSubring ℂ, O.valuation (NF : ℂ) = 1 → (∀ c, totalDegreeEqAeval (C.θ 3) I.c₀ p c ∈ O) →
      (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) I.c₀ p c) = 1) →
      ∀ ω ω', (∀ a, O.valuation (Λ.U I.c₀ p (a, ω) - Λ.U I.c₀ p (a, ω')) < 1) → ω = ω')
    (u1 : O.valuation ((N * M * ν * NF : ℕ) : ℂ) = 1) (primrecGtUnpair : O.valuation ((e * Nat.card Λ.G : ℕ) : ℂ) = 1)
    (wittVector : O.valuation ((N * (e * Nat.card Λ.G * P).factorial : ℕ) : ℂ) = 1)
    (top : ∀ x x', V x ≠ V x' → ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (mvPolynomialInProof_8 T) (ν * (V x - V x')) = 0 ∧
      μ.degree = (Q.coeff 0).totalDegree ∧ O.valuation (((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs : ℂ) = 1)
    {ξ : Fin m' → F} (G : subgroupInProof_3 Λ F) (ev : subringInProof_15 ξ →+* ℂ) (gt : G.MatrixGeneralPositionCondition I (val ev) x) (hy : ∀ i, val ev (ξ i) = y i) (mU : ∀ x, G.U false x ∈ subringInProof_15 ξ)
    (φ : subringInProof_15 T →+* F) (g : Λ.G) (pairIdentity : ∀ x, φ x ∈ subringInProof_15 ξ) (f1 : val φ (T (.inl 0)) ^ (e * Nat.card Λ.G) = ξ I.z)
    (f2 : ∀ r, ∃ k, val φ (up T (e * Nat.card Λ.G) r) = ξ k) (f3Impl : ∀ ψ ∈ Ψ, val φ (N * i ψ) = N * ξ (s ψ))
    (f4 : ∀ x, val φ (ν * V x) = ν * Λ.mapDomainEqDegree g (G.U false) x) : ∃ s : Finset (subringInProof_15 ξ), ∀ (τ : F ≃+* F) g, (∀ i, τ (ξ i) = ξ i) →
      (∀ a ∈ s, O.valuation (val ev (τ a - a)) < 1) → (∀ a, τ (G.U false a) = Λ.mapDomainEqDegree g (G.U false) a) → subgroupEquiv_3 Λ (fractionRingAlgebraMap l v) g := by
  classical
  have nz : ∀ {r : ℕ}, O.valuation (r : ℂ) = 1 → (r : ℂ) ≠ 0 := fun h => O.valuation.ne_zero_iff.1 (h.trans_ne one_ne_zero)
  have iccSelf := isUnitInProof_7 (dvd_mul_right _ _) wittVector
  have hValuePos_28 := nz (isUnitInProof_7 (a := ν) ⟨N * M * NF, by ring⟩ u1)
  have j0Impl : j ≠ 0 := by rintro rfl; exact valuationEqMatrix (dvd_zero l)
  obtain ⟨q, hq⟩ : ∃ q : subringInProof_15 T →+* ℂ, ∀ b ∈ subringInProof_15 T, val q b = val ev (val φ b) := ⟨ev.comp (φ.codRestrict _ pairIdentity), fun b h => by
    rw [valInProof _ h, valInProof φ h, valInProof ev (pairIdentity _)]; rfl⟩
  have valuationSubringMembership_2 : ∀ (O : ValuationSubring ℂ), (∀ i, (y i : ℂ) ∈ O) → ∀ b : subringInProof_15 T, q b ∈ O := fun O h b => by
    rw [← evalIdentity_13, hq _ b.2, evalIdentity_13]
    exact aMemO.1 (subringGt_7 ev (subringMembership_6 ξ) (pairIdentity b) (pairIdentity b)) O fun i => hy i ▸ h i
  have matrixInProof_10 : ∀ b : subringInProof_15 T, IsAlgebraic ℚ (q b) := fun b => IsIntegral.isAlgebraic ((isIntegralIffPolynomial (algebraMap ℚ ℂ)).2 fun O h => valuationSubringMembership_2 O (fun i =>
    (isIntegralIffPolynomial (algebraMap ℚ ℂ)).1 ((Algebra.IsIntegral.isIntegral (R := ℚ) (y i)).map k.val) O h) b)
  have q1Impl : val q (T (.inl 0)) ^ (e * Nat.card Λ.G) = y I.z := by
    rw [hq _ (subringMembership_6 T _), ← hy, ← f1, valInProof φ (subringMembership_6 T _), valuationEqUnder ev (pairIdentity _)]
  have t0 : val q (T (.inl 0)) ≠ 0 := fun h => z0 (by rw [← q1Impl, h, zero_pow S.e0.ne'])
  have q3Impl : ∀ ψ ∈ Ψ, val q (N * i ψ) = N * y (s ψ) := fun ψ h => by
    rw [hq _ (S.mulMemSubring h), f3Impl ψ h, algebraMapInProof_2 ev (natCast_mem _ _) (subringMembership_6 ξ _), padicValNatIdentity, hy]
  have hMulIdentity_114 : ∀ z, val ev (ν * G.U false z) = ν * Λ.U I.c₀ (x false) z := fun z => by
    rw [algebraMapInProof_2 ev (natCast_mem _ _) (mU z), padicValNatIdentity, gt]
  have q4Impl : ∀ z, val q (ν * V z) = ν * Λ.mapDomainEqDegree g (Λ.U I.c₀ (x false)) z := fun z => by rw [hq _ (S.jV z).2, f4]; exact hMulIdentity_114 _
  obtain ⟨W, hW⟩ := mvPolynomialEqAdjoin (subringInProof_15 T).subtype Subtype.val_injective q O (valuationSubringMembership_2 O derivationGtGt)
  have lt : ∀ b ∈ subringInProof_15 T, W.valuation b < 1 ↔ O.valuation (val q b) < 1 := fun b h => valInProof q h ▸ (hW ⟨b, h⟩).2
  have un : ∀ {r : ℕ}, O.valuation (r : ℂ) = 1 → W.valuation (r : L) = 1 := fun {r} h =>
    ((W.valuation_le_one_iff _).2 (natCast_mem W r)).eq_or_lt.resolve_right fun l =>
      (padicValNatIdentity q r ▸ (lt _ (natCast_mem _ r)).1 l).ne h
  have hψ := (S.tow.2.2.2 L i).2 _ T (.inl 0) .inr O q W P _ S.bas Nat.card_pos (fun r => ⟨nofun, S.mon r⟩)
    (fun b => ⟨valuationSubringMembership_2 O derivationGtGt b, hW b⟩) t0 ((pow_lt_one_iff_of_nonneg zero_le' S.e0.ne').1 (by
      rw [← map_pow, q1Impl, evalIff_4]; exact pow_lt_one₀ zero_le' hValuationLtOne_5 j0Impl)) wittVector fun ψ h => ⟨(primrecSucc ψ h).1, by
        rw [q3Impl ψ h, map_mul, iccSelf, one_mul, (primrecSucc ψ h).2, ← q1Impl, map_pow, ← pow_mul]⟩
  have cyc := fun y z => S.existsEquivPerm (y := y) (z := z) pu (fun r => (hW ⟨_, subringMembership_6 T r⟩).1)
    (S.existsMvPolynomialTotalDegree algebraicIndependent (fun O h ψ b => ⟨_, hψ O h ψ b⟩) fr (un u1)) (un primrecGtUnpair) fun z z' h => (top z z' h).imp fun Q h => h.imp fun μ h =>
      ⟨h.1, h.2.1, fun l => l.ne (by
        have := un h.2.2
        generalize (_ * _ : ℤ) = c at this ⊢
        obtain ⟨c, rfl | rfl⟩ := c.eq_nat_or_neg <;> simpa using this)⟩
  have fix : ∀ ι : L ≃ₐ[submoduleMatrix_5 (up T (e * Nat.card Λ.G))] L, (∀ ψ ∈ Ψ, val q (ι (N * i ψ)) = val q (N * i ψ)) → ∀ ψ ∈ Ψ, ι (i ψ) = i ψ :=
    fun ι h => S.towResolveRightMem ι (S.monPowMulEq ι (commutesSubgroupEquivEq ι)) (val q · = 0) (fun b c d f h => by rw [algebraMapInProof_2 q c f, h, zero_mul])
      (fun ψ b => (valuationBound_11 q (subringMembership_29 S.e0 ι _ (S.mulMemSubring b)) (S.mulMemSubring b)).trans (sub_eq_zero.2 (h ψ b))) fun ψ b => by
        rw [algebraMapInProof_2 q (natCast_mem _ _) (S.mulMemSubring b), padicValNatIdentity, q3Impl ψ b]
        exact mul_ne_zero (nz iccSelf) (mul_ne_zero (nz iccSelf) (O.valuation.ne_zero_iff.1
          ((primrecSucc ψ b).2.trans_ne (pow_ne_zero _ (O.valuation.ne_zero_iff.2 z0)))))
  have lab : ∀ (ι : L ≃ₐ[submoduleMatrix_5 (up T (e * Nat.card Λ.G))] L) γ h, (∀ z, ι (V z) = Λ.mapDomainEqDegree γ V z) →
      (∀ z, val q (ι (ν * V z)) = ν * Λ.mapDomainEqDegree (h * g) (Λ.U I.c₀ (x false)) z) → g * γ * g⁻¹ = h := fun ι γ h b c =>
    mul_inv_eq_iff_eq_mul.2 (Subtype.ext (Equiv.ext fun ω => aevalElimInr Λ (loc.2 false).1 (loc.2 false).2.1 fun d =>
      mul_left_cancel₀ hValuePos_28 ((q4Impl (d, γ.1 ω)).symm.trans (.trans (by rw [map_mul, map_natCast, b]; rfl) (c (d, ω))))))
  obtain ⟨σ, s1, s2, s3Impl⟩ := powDvdIdeal k O _ π _ l _ j lp S.e0 (y I.z).2 π.2 (fun h => by
    rw [h, map_zero, zero_pow j0Impl] at evalIff_4; exact z0 (O.valuation.zero_iff.1 evalIff_4)) hValuationLtOne_5 valuationBound evalIff_4 valuationEqMatrix primrecGtUnpair q1Impl
  obtain ⟨ι₀, h₀⟩ := cjImpl S.e0 S.bas q σ.toRingHom fun r => (f2 r).elim fun c h => by
    rw [hq _ (subalgebraCondition r), h, hy]; exact s2 _ (y c).2
  obtain ⟨γ₀, a₀⟩ := S.arithmeticActionImpl (ι₀ : L →+* L) (fix ι₀ fun ψ b => (h₀ _ (S.mulMemSubring b)).symm.trans (by
    rw [q3Impl ψ b]; exact s2 _ (mul_mem (natCast_mem k N) (y _).2)))
  have hLocIdentity_2 : σ ζ = ζ := loc.1 ▸ s2 _ (y _).2
  obtain ⟨w, mk⟩ := uniformPoints_3 D C ζ S.hz σ I.c₀ _ (loc.2 false).1 _ (loc.2 false).1 (loc.2 false).2.1 hLocIdentity_2 fun c =>
    (loc.2 false).2.2 c ▸ s2 _ (y _).2
  obtain ⟨h, r1, r2⟩ := Λ.overSpec σ _ _ w hLocIdentity_2 mk
  have e₀ := lab ι₀ γ₀ h a₀ fun z => (h₀ _ (S.jV z).2).symm.trans (by
    rw [q4Impl, map_mul, map_natCast]; exact congrArg _ (r2 _ _ _))
  have m₀ : (ι₀, γ₀) ∈ S.H W := ⟨fun b c => (lt _ (sub_mem (subringMembership_29 S.e0 ι₀ b c) c)).2 (by
    rw [valuationBound_11 q (subringMembership_29 S.e0 ι₀ b c) c, ← h₀ b c, valInProof q c]; exact s1 _ (matrixInProof_10 _) (valuationSubringMembership_2 O derivationGtGt _)), a₀⟩
  obtain ⟨r, E, lE, hE⟩ := Nat.exists_eq_pow_mul_and_not_dvd S.e0.ne' l lp.ne_one
  have good : ∀ z ∈ S.H W, subgroupEquiv_3 Λ (fractionRingAlgebraMap l v) (g * z.2 * g⁻¹) := fun z hz => by
    have toSubmoduleInProof_2 := fun ι => aMemSubring_2 (T := T) S.e0 (S.inlEqOne ι ▸ one_mem _)
    have one := ((valuationEqUnder q (toSubmoduleInProof_2 z.1) _).symm.trans (congrArg _ (S.inlEqOne z.1))).trans (valuationEqOne q)
    obtain ⟨c, hc⟩ := s3Impl (val q (z.1 (T (.inl 0)) / T (.inl 0)) ^ E) r (by rw [pow_right_comm, one, one_pow])
      (by rw [← pow_mul, mul_comm E, ← hE, one])
    have : val q (ι₀ (T (.inl 0)) / T (.inl 0)) = σ (val q (T (.inl 0))) / val q (T (.inl 0)) := eq_div_of_mul_eq t0 (by
      rw [← algebraMapInProof_2 q (toSubmoduleInProof_2 ι₀) (subringMembership_6 T _), div_mul_cancel₀ _ (S.bas.1.ne_zero _)]; exact (h₀ _ (subringMembership_6 T _)).symm)
    have := cyc _ _ hz m₀ (k := E) (s := c) ((lt _ (sub_mem (pow_mem (toSubmoduleInProof_2 _) _) (pow_mem (toSubmoduleInProof_2 _) _))).2 (by
      rw [valuationBound_11 q (pow_mem (toSubmoduleInProof_2 _) _) (pow_mem (toSubmoduleInProof_2 _) _), valuationEqUnder q (toSubmoduleInProof_2 _), valuationEqUnder q (toSubmoduleInProof_2 _), hc, this, sub_self, map_zero]
      exact zero_lt_one))
    exact ⟨E, lE, by
      rw [← map_pow, conj_pow, this, ← conj_pow, e₀, map_pow, r1]
      exact (commuteInProof_37 (aevalIff_3 σ w mk l lp.pos)).pow_left c⟩
  have := (isTranscendenceBasisInProof_11 S.e0 S.bas).isAlgebraic_field
  have := PureShimura.N.detIdentityLeM (K := submoduleMatrix_5 (up T (e * Nat.card Λ.G))) (L := L)
  obtain ⟨B, hB⟩ := (⟨isLocallyConstantGt (K := submoduleMatrix_5 (up T (e * Nat.card Λ.G))) V
    {f | ∃ γ, (∀ z, f z = Λ.mapDomainEqDegree γ V z) ∧ ¬ subgroupEquiv_3 Λ (fractionRingAlgebraMap l v) (g * γ * g⁻¹)}ᶜ⟩ :
    IsClosed {ι : L ≃ₐ[submoduleMatrix_5 (up T (e * Nat.card Λ.G))] L | ∃ γ, (∀ z, ι (V z) = Λ.mapDomainEqDegree γ V z) ∧ ¬ subgroupEquiv_3 Λ (fractionRingAlgebraMap l v) (g * γ * g⁻¹)}).isCompact.elim_finite_subcover
    (fun b : subringInProof_15 T => {ι | ¬ W.valuation (ι b - b) < 1}) (fun b => PureShimura.N.constEqC b.1 {z | ¬ W.valuation (z - b) < 1})
    fun ι ⟨γ, b, c⟩ => by_contra fun d => c (good (ι, γ) ⟨fun z hz => not_not.1 fun f => d (Set.mem_iUnion.2 ⟨⟨z, hz⟩, f⟩), b⟩)
  refine ⟨B.image fun b => ⟨φ b, pairIdentity b⟩, fun τ γ b c d => by_contra fun supportLeLog => ?_⟩
  obtain ⟨ι, hι⟩ := cjImpl S.e0 S.bas φ τ.toRingHom fun r => (f2 r).elim fun c h => h ▸ b c
  replace hι : ∀ z ∈ subringInProof_15 T, val φ (ι z) = τ (val φ z) := fun z h => (hι z h).symm
  obtain ⟨γ', a'⟩ := S.arithmeticActionImpl (ι : L →+* L) (fix ι fun ψ h => by
    rw [hq _ (subringMembership_29 S.e0 ι _ (S.mulMemSubring h)), hq _ (S.mulMemSubring h), hι _ (S.mulMemSubring h), f3Impl ψ h, map_mul, map_natCast, b])
  have e' := lab ι γ' γ a' fun z => by
    rw [hq _ (subringMembership_29 S.e0 ι _ (S.jV z).2), hι _ (S.jV z).2, f4, map_mul, map_natCast, Ls.mapDomainEqDegree, d]; exact hMulIdentity_114 _
  obtain ⟨z, hz, f⟩ := Set.mem_iUnion₂.1 (hB (a := ι) ⟨γ', a', e' ▸ supportLeLog⟩)
  have idealMvPolynomial := subringMembership_29 S.e0 ι _ z.2
  refine f ((lt _ (sub_mem idealMvPolynomial z.2)).2 ?_)
  rw [hq _ (sub_mem idealMvPolynomial z.2), valuationBound_11 φ idealMvPolynomial z.2, hι _ z.2, evalIdentity_13]
  exact c _ (Finset.mem_image_of_mem _ hz)
end
open MvPolynomial SiegelModularVarieties.IntegralClosureBounds.hMap_9 PureShimura.H.MonicScaleRootsIffCoeffScaleRootsTheory PureShimura.H.SubringClassBasTheory PureShimura.H.PowFstPowSndTheory PureShimura.Dt
open SiegelModularVarieties.IntegralClosureBounds hiding PbImpl
open SiegelModularVarieties.F (totalDegreeEqAeval)

theorem comapIffValuation_3 {k : snocLast} {O O' : ValuationSubring ℂ} (h : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ)) {N : ℕ}
    (e : O.valuation (N : ℂ) = 1) : O'.valuation (N : ℂ) = 1 := by
  have := (SiegelModularVarieties.hPowIdentity_8.comapIffValuation_7 O (algebraMap k ℂ) (N : k) 1).2 (by simpa using e)
  rw [← h, SiegelModularVarieties.hPowIdentity_8.comapIffValuation_7] at this
  simpa using this

open Classical in
theorem _root_.MixedShimura.R.fderivLeNonnegative (uniformPoints_3 : SubringSpanBoundCondition) (hm : MvPolynomialAevalCondition_10) (free : RangeGenCondition) (powDvdIdeal : ForAllDataIsLocalRingCondition) (pu : ForAllDataValuationSubringCondition) (algebraicIndependent : PureShimura.N.ValueGroupValuationSubringCondition) : MixedShimura.R.FrameConditionCondition := by
  intro D C ζ hz m₀ n N e M K _ _ _ j Ψ t b c₀ p hp inlInr_2 e0 M0 p0 ht
  generalize hΨ : insert (0 : K) Ψ = matrixMvPolynomial_41
  intro hb
  have h0 : Ψ ⊆ matrixMvPolynomial_41 := hΨ ▸ @Finset.subset_insert _ (_) _ _
  have h1 : ∀ o, b o = 0 ∨ b o ∈ Ψ := fun o => (@Finset.mem_insert _ (_) _ _ _).1 (hΨ ▸ (hb o).1)
  by_cases hψ : ∀ ψ ∈ Ψ, N * ψ ∈ subringInProof_15 t
  swap
  · exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ tow => (hψ tow.2.2.1).elim⟩
  obtain ⟨q, c1, hq, eq⟩ := evalEqZero_16 (T := t) (a := fun c => N * b (some c)) fun c =>
    (h1 _).elim (fun h => by rw [h, mul_zero]; exact zero_mem _) (hψ _)
  obtain ⟨𝓖, hCover_6⟩ := IsNoetherian.noetherian (RingHom.ker (mvPolynomialInProof_8 (Subtype.val : matrixMvPolynomial_41 → K)))
  choose sz heightLeFinrank using existsMatrix_12 (τ := matrixMvPolynomial_41)
  obtain ⟨c3Impl, fr⟩ := free D C ζ hz m₀
  have x1 := (hMap_9.PbImpl.const e).mul hMap_9.PbImpl.idImpl
  have x2Impl := x1.mul hMap_9.PbImpl.idImpl
  have y1Impl := (x2Impl.add hMap_9.PbImpl.idImpl).add (hMap_9.PbImpl.const (c1 + N * M + 1))
  have z1Impl := ((constGt_3 (constGt_3 y1Impl)).add (hMap_9.PbImpl.const 1)).add (fMembership_5 2 ((fMembership_5 (Fintype.card (Fin (C.r 3)))
    ((hMap_9.PbImpl.const (n ^ n)).mul y1Impl)).mul y1Impl))
  have powBoundInProof_2 := (hMap_9.PbImpl.const m₀).mul hMap_9.PbImpl.idImpl
  obtain ⟨ofNatCond, h4⟩ := (((hMap_9.PbImpl.const (N * M)).add (fMembership_5 c3Impl hMap_9.PbImpl.idImpl)).add (x1.add (x2Impl.mul x2Impl))).add
    ((powBoundInProof_2.mul powBoundInProof_2).mul (((z1Impl.mul z1Impl).mul (z1Impl.mul z1Impl)).add ((z1Impl.add (hMap_9.PbImpl.const 1)).mul z1Impl)))
  refine ⟨ofNatCond + 𝓖.sup sz + M + 3, fun a m I s s' x k _ y P 𝒬 tow hI ht' loc countablePolynomial z0 r1 r2 addBound hQ =>
    ⟨fun O h => ?_, fun l Y Λ lp Pl hMap_6 => ?_⟩⟩
  · obtain ⟨c, -, π, i, i0, -, d, -, f⟩ := hQ O h
    exact ⟨c, (SiegelModularVarieties.hPowIdentity_8.comapIffValuation_6 O (algebraMap k ℂ) _).1 (f ▸ pow_lt_one₀ zero_le' d i0.ne')⟩
  by_cases ha : ∀ ψ ∈ Ψ, a ψ < P
  swap
  · exact ⟨1, one_pos, Nat.one_le_two_pow, fun _ _ => ⟨0, fun O _ h => (ha fun ψ b => ((hQ O h).2.1 ψ b).1).elim⟩⟩
  subst hI
  replace h4 := h4 (P + Y) (by omega)
  dsimp only at h4
  obtain ⟨L, _, _, _, i, J, T, hT, hJImpl, mon, tr⟩ := chartImpl ht j fun r => e * Nat.card Λ.G * a (t r)
  have coreInProof_2 : (M : L) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have hu : ∀ o, M * (i (b o) / M) = i (b o) := fun o => mul_div_cancel₀ _ coreInProof_2
  have ju : ∀ o, J (i (b o) / M) = elimMvPolynomial C ζ I.c₀ p o := fun o => by
    rw [map_div₀, hJImpl, (hb o).2, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 M0.ne')]
  obtain ⟨q', V, hq', hV⟩ := evalIdentity_72 Λ hp p0 J fun c => ju (some c)
  have mvPolynomialInl : Nat.card Λ.G ≤ P + Y := Λ.card.2.trans (Nat.le_add_left _ _)
  have eXImpl : ∀ {c}, c ≤ P → e * Nat.card Λ.G * c ≤ e * (P + Y) * (P + Y) := fun h =>
    Nat.mul_le_mul (Nat.mul_le_mul_left e mvPolynomialInl) (h.trans (Nat.le_add_right _ _))
  obtain ⟨R, zMod_4, hboundaryEq⟩ := powEquivSubmoduleMatrix hT (t := fun r => i (t r)) (Y := e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1))
    (natDegreeScaleRoots hq' (by omega)) (natDegreeScaleRoots hq (by omega)) (mul_pos inlInr_2 M0) (boundedDegree_13 Nat.lt_two_pow_self.le (by omega)) (fun r => by
      rw [mon]
      exact ⟨(((HsImpl.existsArithmeticAbelianHeights _).pow _).mul (HsImpl.existsArithmeticAbelianHeights _)).mono (by have := eXImpl (ha _ (tow.2.1 r)).le; omega) (by simpa using powBoundInProof_73 _),
        mul_mem (pow_mem (intermediateFieldSubsetAdjoinMem T _) _) (intermediateFieldSubsetAdjoinMem T _)⟩) (u := fun c => i (b (some c)) / M) fun c => by
      rw [Nat.cast_mul, mul_assoc, hu, ← map_natCast i, ← map_mul,
        show mvPolynomialInProof_8 (fun r => i (t r)) = i.comp (mvPolynomialInProof_8 t) from RingHom.ext fun f => (aevalIdentity_56 i t f).symm, ← Polynomial.hom_eval₂, eq, map_zero]
  generalize e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1) = Y' at h4 zMod_4 hboundaryEq
  generalize hZImpl : rtImpl (rtImpl Y') + 1 + ((n ^ n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2 = Z at h4
  rw [← Nat.cast_pow] at hboundaryEq
  have S : mvPolynomialInProof_2 Λ I.c₀ p Ψ t N e M ((N * M) ^ rtImpl Y') a i J T (fun o => i (b o) / M) V := ⟨hm, hz, hp, p0, tow, hT, mon, M0,
    mul_pos e0 Nat.card_pos, fun o => ⟨ju o, (h1 o).imp (fun h => by rw [h, map_zero, zero_div]) fun h => ⟨_, h, hu o⟩⟩,
    fun z => ⟨(hV z).1, (hboundaryEq _ (hV z).2).1⟩⟩
  have key : ∀ z : Λ.A × Λ.A, ∃ N' : ℕ, 0 < N' ∧ N' ≤ 2 ^ (Z * Z * (Z * Z) + (Z + 1) * Z) ∧ (V z.1 ≠ V z.2 →
      ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (mvPolynomialInProof_8 T) (((N * M) ^ rtImpl Y' : ℕ) * (V z.1 - V z.2)) = 0 ∧
        μ.degree = (Q.coeff 0).totalDegree ∧ N' = ((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs) := fun z => by
    by_cases h : V z.1 = V z.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun a => (a h).elim⟩
    have := (hboundaryEq _ (hV z.1).2).2 _ (hV z.2).2
    obtain ⟨Q, μ, N', a1, a2, a3, a4Impl, ackBound_2⟩ := evalEqDegree hT (Z := Z) (mul_ne_zero (Nat.cast_ne_zero.2 (pow_pos (mul_pos inlInr_2 M0) _).ne')
      (sub_ne_zero.2 h)) (monoLeRfl this.1 (by omega)) ((cardBound_53 hT this.2).trans (by omega))
    exact ⟨N', a4Impl, ackBound_2, fun _ => ⟨Q, μ, a1, a2, a3⟩⟩
  choose N' n0 n1 n2Impl using key
  obtain ⟨NF, pairIdentity, f1, f2⟩ := fr l Y Λ hMap_6
  have kX := Nat.mul_le_mul_left m₀ (Λ.card.1.trans (Nat.le_add_left Y P))
  refine ⟨N * M * NF * (e * Nat.card Λ.G * (e * Nat.card Λ.G * P).factorial) * ∏ z, N' z,
    mul_pos (mul_pos (mul_pos (mul_pos inlInr_2 M0) pairIdentity) (mul_pos S.e0 (Nat.factorial_pos _))) (Finset.prod_pos fun z _ => n0 z),
    boundedDegree_13 (spanLeCard_2 (spanLeCard_2 (spanLeCard_2 Nat.lt_two_pow_self.le (boundedDegree_13 f1 (Nat.pow_le_pow_left (Nat.le_add_left Y P) c3Impl)))
      (spanLeCard_2 (boundedDegree_13 Nat.lt_two_pow_self.le (Nat.mul_le_mul_left e mvPolynomialInl)) (factorialLePow (eXImpl le_rfl))))
      (boundedDegree_13 (prodLeCard_4 n1) (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul kX kX))))
      (h4.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun v aevalIff_3 => ⟨0, fun valuationSubringRatFunc_4 O h _ nd hO => ?_⟩⟩
  obtain ⟨w2Impl, submoduleExpSym, π, j', j0Impl, fromBlocksInProof_2, submoduleInProof_20, hValuationEqMax, mvPolynomialEval⟩ := hQ valuationSubringRatFunc_4 h
  rw [← hO] at w2Impl submoduleExpSym submoduleInProof_20 hValuationEqMax mvPolynomialEval
  rw [Bool.eq_false_iff.2 ht']
  intro F _ _ _ ξ G ev ok gt hy smImpl
  replace smImpl : ∀ f, matrixInProof_9 f P → aeval y f = 0 → aeval ξ f = 0 := fun f a c =>
    smImpl f a ((aevalIdentity_56 (algebraMap k ℂ) y f).symm.trans (by rw [c, map_zero]))
  have u := comapIffValuation_3 hO nd
  have arithmeticActionDistBound := isUnitInProof_7 (dvd_mul_right _ _) u
  have ub := isUnitInProof_7 (dvd_mul_right _ _) arithmeticActionDistBound
  have submoduleInProof_54 := isUnitInProof_7 (dvd_mul_left _ _) arithmeticActionDistBound
  have isUnitDet := isUnitInProof_7 (dvd_mul_right _ _) ub
  have z1Impl : (y I.z : ℂ) ≠ 0 := fun h => z0 (Subtype.ext h)
  have finrankEqSubmodule : ∀ {c d : k} {r : ℕ}, (O.comap (algebraMap k ℂ)).valuation c = (O.comap (algebraMap k ℂ)).valuation d ^ r →
      O.valuation c = O.valuation d ^ r := fun h => by
    rw [← map_pow, SiegelModularVarieties.hPowIdentity_8.comapIffValuation_7, map_pow, map_pow] at h; exact h
  have k1Impl : ∀ f : MvPolynomial matrixMvPolynomial_41 ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0 :=
    (fun f hf => (Ideal.span_le (I := RingHom.ker (mvPolynomialInProof_8 fun ψ : matrixMvPolynomial_41 => ξ (s ψ)))).2 (fun f hf => (aeval_rename _ _ _).symm.trans
      (smImpl (rename (fun ψ : matrixMvPolynomial_41 => s ψ) f) (fun t ρ a c => aeval_rename (fun ψ : matrixMvPolynomial_41 => s ψ) t f ▸ matrixInProof_46 (heightLeFinrank f)
        ((Finset.le_sup hf).trans (by omega)) _ ρ a fun _ => c _) ((aeval_rename _ _ _).trans (r1 f (hCover_6.le (Ideal.subset_span hf))))))
      (hCover_6.ge hf))
  have k2Impl : ∀ o, ξ (s (b o)) = M * ξ (o.elim I.ζ (I.u false)) := (fun o => by
      simpa [sub_eq_zero] using smImpl _ (matrixInProof_46 (matrixAck (matrixInProof_46 (matrixMvPolynomial_2 (s (b o))) (Nat.le_add_left 1 M)) (matrixInProof_99
        (matrixMvPolynomial_8 (n := M) Nat.lt_two_pow_self.le) (matrixMvPolynomial_2 (o.elim I.ζ (I.u false))))) (by omega)) (by simp [r2]))
  have k3 : ∀ r, ξ (s (t r)) = ξ I.z ^ a (t r) * ξ (s' r) := fun r => by
      simpa [sub_eq_zero] using smImpl _ ((((submoduleInProof_10.X (s (t r))).mono (by omega) le_rfl).intermediateFieldGt ((((submoduleInProof_10.X I.z).pow (a (t r))).mul
        (submoduleInProof_10.X (s' r))).mono (by have := ha _ (tow.2.1 r); omega) (B' := 1) (by simp))).mono le_rfl
        (by simpa [one_add_one_eq_two] using logHeightLeLog (a := 1) (b := P) (by omega))) (by simp [addBound])
  have k4 : ∀ z, V z ∈ subringInProof_15 fun o => i (b o) / M := fun z => subringMembership_12 (.id L)
    (fun c => subringMembership_6 (fun o => i (b o) / M) (some c)) (subringIffIsIntegralElem.2 ⟨q', hq'.1, (hV z).2⟩)
  have k5 : ξ I.z ≠ 0 := fun h => z1Impl ((hy _).symm.trans (by rw [h, valueEqZero_2]))
  obtain ⟨φ, g, g0Impl, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := S.mvPolynomialEqAeval tr h0 (fun o => ⟨(hb o).1, hu o⟩) k4 G ok k5 k1Impl k2Impl k3
  obtain ⟨q'', V', hq'', hV'⟩ := evalIdentity_72 Λ (ok.1.2 false).1 (ok.1.2 false).2.1 G.j (ok.1.2 false).2.2
  refine S.valuationBound uniformPoints_3 powDvdIdeal pu algebraicIndependent loc aevalIff_3 lp z1Impl w2Impl (fun ψ h => ⟨(submoduleExpSym ψ h).1.le, finrankEqSubmodule (submoduleExpSym ψ h).2⟩) ((SiegelModularVarieties.hPowIdentity_8.comapIffValuation_6 O _ _).1 submoduleInProof_20)
    (fun z h c => (SiegelModularVarieties.hPowIdentity_8.finrankLeDegree O _ _ _).1 (hValuationEqMax ⟨z, h⟩ ((SiegelModularVarieties.hPowIdentity_8.comapIffValuation_6 O _ _).2 c))) (finrankEqSubmodule mvPolynomialEval)
    (Nat.not_dvd_of_pos_of_lt j0Impl (by omega)) (fun O => f2 p hp _ O p0) ?_ (isUnitInProof_7 (dvd_mul_right _ _) submoduleInProof_54) ?_
    (fun z z' h => ?_) G ev gt hy (fun z => ?_) φ g g0Impl g1 g2 continuousLinearMapInProof subgroupInProof_2
  · rw [mul_right_comm, Nat.cast_mul, map_mul, ub, Nat.cast_pow, map_pow, isUnitDet, one_pow, one_mul]
  · rw [Nat.cast_mul, map_mul, isUnitInProof_7 (dvd_mul_right _ _) isUnitDet, isUnitInProof_7 (dvd_mul_left _ _) submoduleInProof_54, one_mul]
  · obtain ⟨Q, μ, a1, a2, a3⟩ := n2Impl (z, z') h
    exact ⟨Q, μ, a1, a2, a3 ▸ isUnitInProof_7 ((Finset.dvd_prod_of_mem N' (Finset.mem_univ (z, z'))).mul_left _) u⟩
  · rw [← G.j.injective ((hV' z).1.trans (ok.2 false z).symm)]
    exact subringMembership_12 (.id F) (fun c => subringMembership_6 ξ _) (subringIffIsIntegralElem.2 ⟨q'', hq''.1, (hV' z).2⟩)

end PureShimura.H.TowEqFalseIffTheory
