import P.SiegelThetaBounds.ThetaMapImages.ArithmeticAction

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.TowEqFalseIffTheory
open MvPolynomial PureShimura.H.SubringClassBasTheory PureShimura.H.PowFstPowSndTheory PureShimura.Dt SiegelModularVarieties.IntegralClosureBounds
open SiegelModularVarieties.F (totalDegreeEqAeval)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {ζ : ℂ} {m m' l Y n : ℕ} {K L F : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
  [Field F] [CharZero F] [IsAlgClosed F] {Λ : Ls C ζ m l Y} {I : CardZModCondition C m'} {p : MatrixMvPolynomialCondition D.n ℝ} {Ψ matrixMvPolynomial_41 : Finset K} {t : Fin n → K}
  {N e M ν : ℕ} {a : K → ℕ} {i : K →+* L} {J : L →+* ℂ} {T : Fin 1 ⊕ Fin n → L} {u : Option (Fin (C.r 3)) → L} {V : Λ.A → L}
  {s : K → Fin m'} {s' : Fin n → Fin m'} {b : Option (Fin (C.r 3)) → K}

theorem commuteInProof_37 {k : ℕ} {A B : FlipCondition k ℤ} (h : expSym l (A * B) (B * A)) : Commute (fractionRingAlgebraMap l A) (fractionRingAlgebraMap l B) := by
  show (Int.castRingHom (ZMod l)).mapMatrix A * (Int.castRingHom (ZMod l)).mapMatrix B =
    (Int.castRingHom (ZMod l)).mapMatrix B * (Int.castRingHom (ZMod l)).mapMatrix A
  rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
  exact Matrix.ext fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 (h i j)

theorem mvPolynomialInProof_2.mvPolynomialEqAeval (S : mvPolynomialInProof_2 Λ I.c₀ p Ψ t N e M ν a i J T u V) (tr : ∀ P : Polynomial K, P.eval₂ i (T (.inl 0)) = 0 → P = 0) (h0 : Ψ ⊆ matrixMvPolynomial_41)
    (hb : ∀ o, b o ∈ matrixMvPolynomial_41 ∧ M * u o = i (b o)) (hV : ∀ x, V x ∈ subringInProof_15 u) {ξ : Fin m' → F} (G : subgroupInProof_3 Λ F) (ok : G.SubringLamCondition I ξ) (z0 : ξ I.z ≠ 0)
    (r1 : ∀ f : MvPolynomial matrixMvPolynomial_41 ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0)
    (r2 : ∀ o, ξ (s (b o)) = M * ξ (o.elim I.ζ (I.u false))) (addBound : ∀ r, ξ (s (t r)) = ξ I.z ^ a (t r) * ξ (s' r)) :
    ∃ (φ : subringInProof_15 T →+* F) (g : Λ.G), (∀ x, φ x ∈ subringInProof_15 ξ) ∧ val φ (T (.inl 0)) ^ (e * Nat.card Λ.G) = ξ I.z ∧
      (∀ r, ∃ k, val φ (up T (e * Nat.card Λ.G) r) = ξ k) ∧ (∀ ψ ∈ Ψ, val φ (N * i ψ) = N * ξ (s ψ)) ∧
      ∀ x, val φ (ν * V x) = ν * Λ.mapDomainEqDegree g (G.U false) x := by
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (ξ I.z) S.e0
  have mvPowerSeriesConstantCoeff_5 : τ ≠ 0 := fun h => z0 (by rw [← hτ, h, zero_pow S.e0.ne'])
  obtain ⟨w, hw⟩ : ∃ w : matrixMvPolynomial_41 ⊕ Option (Fin (C.r 3)) ⊕ Fin 1 ⊕ Fin n → L, w = Sum.elim (fun ψ : matrixMvPolynomial_41 => i ψ) (Sum.elim u T) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ := existsToSubfieldCountable (Polynomial.eval₂RingHom (i.comp (mvPolynomialInProof_8 (Subtype.val : matrixMvPolynomial_41 → K))) (T (.inl 0)))
    (Polynomial.eval₂RingHom (mvPolynomialInProof_8 fun ψ : matrixMvPolynomial_41 => ξ (s ψ)) τ) (fun f h => by
      have := tr (f.map (mvPolynomialInProof_8 Subtype.val)) ((Polynomial.eval₂_map _ _ _).trans h)
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
      exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left (r1 _ ((Polynomial.coeff_map (mvPolynomialInProof_8 _) k).symm.trans
        (congrArg (·.coeff k) this))) _) (w := w)
    (w' := Sum.elim (fun ψ : matrixMvPolynomial_41 => ξ (s ψ)) (Sum.elim (fun o => ξ (o.elim I.ζ (I.u false))) (Sum.elim (fun _ => τ) fun r => ξ (s' r)))) (by
      subst hw
      rintro (ψ | o | r | r)
      · exact ⟨1, .C (X ψ), by simp [mvPolynomialInProof_8]⟩
      · exact ⟨M, .C (X ⟨_, (hb o).1⟩), by simp [mvPolynomialInProof_8, S.M0.ne', (hb o).2, r2]⟩
      · exact ⟨1, .X, by simp [Subsingleton.elim r 0]⟩
      · exact ⟨.X ^ (e * Nat.card Λ.G * a (t r)), .C (X ⟨_, h0 (S.tow.2.1 r)⟩), by simp [mvPowerSeriesConstantCoeff_5], by simp [mvPolynomialInProof_8, S.mon r],
          by simp only [map_pow, pow_mul _ _ (a (t r))]; simp [mvPolynomialInProof_8, addBound, ← hτ]⟩)
  have tendstoGtAtTop_2 := subringMembership_6 w
  have m1 : ∀ ψ ∈ Ψ, i ψ ∈ subringInProof_15 w ∧ val φ (i ψ) = ξ (s ψ) := fun ψ h => by
    subst hw; exact ⟨tendstoGtAtTop_2 (.inl ⟨ψ, h0 h⟩), hφ (.inl ⟨ψ, h0 h⟩)⟩
  have prodEqMul : ∀ o, u o ∈ subringInProof_15 w ∧ val φ (u o) = ξ (o.elim I.ζ (I.u false)) := fun o => by
    subst hw; exact ⟨tendstoGtAtTop_2 (.inr (.inl o)), hφ (.inr (.inl o))⟩
  have maxLeMaxRightMap : ∀ r, T r ∈ subringInProof_15 w ∧ val φ (T r) = Sum.elim (fun _ => τ) (fun r => ξ (s' r)) r := fun r => by
    subst hw; exact ⟨tendstoGtAtTop_2 (.inr (.inr r)), hφ (.inr (.inr r))⟩
  have le : subringInProof_15 T ≤ subringInProof_15 w := fun _ => subringMembership_12 (.id L) fun r => (maxLeMaxRightMap r).1
  have rangeIff_2 : ∀ x, V x ∈ subringInProof_15 w := fun x => subringMembership_12 (.id L) (fun o => (prodEqMul o).1) (hV x)
  have evalIff_4 : ∀ x ∈ subringInProof_15 T, val (φ.comp (Subring.inclusion le)) x = val φ x := fun x h => (valInProof _ h).trans (valInProof φ (le h)).symm
  obtain ⟨g, hg⟩ := spec S.hm S.hz Λ S.hp S.p0 (ok.1.2 false).1 (ok.1.2 false).2.1 J (fun o => (S.ju o).1) (fun x => (S.jV x).1)
    (G.j.comp φ) (fun o => (prodEqMul o).1) rangeIff_2 fun o => by
      rw [unfoldIsUnitEq, (prodEqMul o).2]
      cases o
      exacts [ok.1.1, (ok.1.2 false).2.2 _]
  have e1 := (congrArg (· ^ _) ((evalIff_4 _ (subringMembership_6 T _)).trans (maxLeMaxRightMap (.inl 0)).2)).trans hτ
  refine ⟨φ.comp (Subring.inclusion le), g, fun x => ?_, e1, Sum.forall.2 ⟨fun _ => ⟨_, (valuationEqUnder _ (subringMembership_6 T _) _).trans e1⟩,
    fun r => ⟨_, (evalIff_4 _ (subringMembership_6 T _)).trans (maxLeMaxRightMap (.inr r)).2⟩⟩, fun ψ h => ?_, fun x => ?_⟩
  · rw [← evalIdentity_13, evalIff_4 _ x.2]
    refine subringMembership_12 (.id F) (fun k => hφ k ▸ ?_) (subringGt_7 φ (subringMembership_6 w) (le x.2) (le x.2))
    rcases k with ψ | o | r | r
    exacts [subringMembership_6 _ _, subringMembership_6 _ _, aMemSubring_2 S.e0 (hτ ▸ subringMembership_6 _ _), subringMembership_6 _ _]
  · rw [evalIff_4 _ (S.mulMemSubring h), algebraMapInProof_2 φ (natCast_mem _ _) (m1 ψ h).1, padicValNatIdentity, (m1 ψ h).2]
  · rw [evalIff_4 _ (S.jV x).2, algebraMapInProof_2 φ (natCast_mem _ _) (rangeIff_2 x), padicValNatIdentity]
    exact congrArg _ (G.j.injective (((unfoldIsUnitEq φ G.j _).symm.trans (hg x)).trans (ok.2 false _).symm))

theorem mvPolynomialInProof_2.ofRealIdentity_4 (S : mvPolynomialInProof_2 Λ I.c₀ p Ψ t N e M ν a i J T u V) (uniformPoints_3 : SubringSpanBoundCondition) (powDvdIdeal : ForAllDataIsLocalRingCondition) (pu : ForAllDataValuationSubringCondition) (algebraicIndependent : PureShimura.N.ValueGroupValuationSubringCondition) (aevalIff_3 : ExpSymCharZeroCondition C)
    {x} {k : snocLast} [NumberField k] {y : Fin m' → k} {U N₀ v} {P NF j : ℕ} (loc : RelativeInequalityAt I ζ x fun i => y i) (ad : LieValuationPrimesCondition_3 D U (x false))
    (pr : D.AddSubmonoidFormIsHomogeneousData U N₀ v) (lp : l.Prime) (z0 : (y I.z : ℂ) ≠ 0) {O : ValuationSubring ℂ} (derivationGtGt : ∀ i, (y i : ℂ) ∈ O)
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
      exact (commuteInProof_37 (aevalIff_3 σ _ w U N₀ v mk ad pr l lp.pos)).pow_left c⟩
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

end PureShimura.H.TowEqFalseIffTheory
