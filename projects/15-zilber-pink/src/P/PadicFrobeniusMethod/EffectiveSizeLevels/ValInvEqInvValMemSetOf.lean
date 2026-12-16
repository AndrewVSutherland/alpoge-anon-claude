import P.PadicFrobeniusMethod.EffectiveSizeLevels.SMemEval
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.TwoValMulTheory
open Matrix PureShimura.L Decompositions IsLocalRing
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open PadicFrobenius (matrixInProof_24 SubmoduleCondition ex AddSubgroupMonoEqZeroOfNegEqZeroOf)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {Λ : LtImpl l} {μ : Fin l → ℤ}
section
variable {R R' : Type} [CommRing R] [CommRing R'] {g u : FlipCondition n R} {Z : MatrixMvPolynomialCondition n R}
theorem blockTriangularIff : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g ↔ g ∈ submoduleInProof_7 H R (addSubgroupLam μ) := forall₂_congr fun i j => imp_congr_left (by
  rw [← sub_neg, ← sub_dotProduct]; exact not_le.symm)
theorem expIdentity_6 (φ : R →+* R') (h : IsUnit (2 : R)) : φ.mapMatrix (ex H Z) = ex H fun i => φ (Z i) := by
  have h' : IsUnit (2 : R') := map_ofNat φ 2 ▸ h.map φ
  rw [ex, ex, map_add, map_add, map_one, Decompositions.algebraMapIdentity_2, ← Decompositions.algebraMapIdentity_2, ← map_pow, ← show φ (Ring.inverse 2) = Ring.inverse 2 from
    h'.mul_left_cancel (by rw [Ring.mul_inverse_cancel _ h', ← map_ofNat φ 2, ← map_mul, Ring.mul_inverse_cancel _ h, map_one])]
  exact congrArg _ (Matrix.ext fun _ _ => map_mul φ _ _)
theorem submoduleMembership_77 (h : SubmoduleCondition H μ Λ Z) : ad H.L R Z ∈ submoduleInProof_7 H R {v | v ⬝ᵥ μ = -1} := submoduleMembership_7 fun i f => by_contra fun z => f (h i z).1
theorem mulMemSubmodule_3 {A B : FlipCondition n R} {a b : ℤ} (h : A ∈ submoduleInProof_7 H R {v | v ⬝ᵥ μ = a}) (k : B ∈ submoduleInProof_7 H R {v | v ⬝ᵥ μ = b}) :
    A * B ∈ submoduleInProof_7 H R {v | v ⬝ᵥ μ = a + b} := mulMemSubmodule h k fun v p w q => (add_dotProduct v w μ).trans (congrArg₂ _ p q)
theorem existsElimSingle (γ : TwoFamGenSymData H R) (c : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : u ∈ mvPolynomialInProof_6 H Λ ⊤ (-μ)) : ∃ Z, SubmoduleCondition H μ Λ Z ∧ u = ex H Z := by
  refine submonoidClosureLe (P := fun u => ∃ Z, SubmoduleCondition H μ Λ Z ∧ u = ex H Z) ⟨0, fun _ z => (z rfl).elim, by simp [ex, valueEqZero]⟩
    (fun i _ b a _ => ⟨a • Pi.single i 1, fun j z => ?_, by rw [ex, matrixMapSmulEq, smul_pow, smul_smul, x]⟩) ?_ h
  · obtain rfl : j = i := by_contra fun f => z (by simp [f])
    exact ⟨by have := b.2; have := abs_le.1 (c j); rw [dotProduct_neg] at *; omega, b.1⟩
  rintro _ _ ⟨Z, a, rfl⟩ ⟨Z', b, rfl⟩
  refine ⟨Z + Z', fun i z => (em (Z i = 0)).elim (fun f => b i fun f' => z (by simp [f, f'])) (a i), ?_⟩
  have t : ∀ {M : FlipCondition n R}, M ∈ submoduleInProof_7 H R {v | v ⬝ᵥ μ = -1 + -1 + -1} → M = 0 := fun k => Matrix.ext fun i j => k i j fun f => by
    have := abs_le.1 (c i)
    have := abs_le.1 (c j)
    rw [Set.mem_setOf, sub_dotProduct] at f
    omega
  have t1 := t (mulMemSubmodule_3 (mulMemSubmodule_3 (submoduleMembership_77 a) (submoduleMembership_77 b)) (submoduleMembership_77 b))
  have t2 := t (mulMemSubmodule_3 (mulMemSubmodule_3 (submoduleMembership_77 a) (submoduleMembership_77 a)) (submoduleMembership_77 b))
  have cm := mulIdentity_3 (L := H.L) Z Z'
  rw [show ad H.L R Z *ᵥ Z' = 0 from funext fun i => submoduleMembership_10 (S' := {v | v ⬝ᵥ μ = -1}) (S'' := {v | v ⬝ᵥ μ = -1 + -1}) (submoduleMembership_77 a)
    (fun j f => by_contra fun z => f (b j z).1) (fun v p w q => (add_dotProduct v w μ).trans (congrArg₂ _ p q)) i fun f => by
      have := abs_le.1 (c i)
      rw [Set.mem_setOf] at f
      omega, valueEqZero, eq_comm, sub_eq_zero] at cm
  have := Ring.mul_inverse_cancel _ γ.two
  simp only [ex, addIdentity_2, sq, mul_add, add_mul, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, ← mul_assoc, t1, t2, ← cm,
    zero_mul, smul_zero, smul_add]
  linear_combination (norm := module) (-this) • (ad H.L R Z * ad H.L R Z')
theorem rangeFilterMembership (φ : R →+* R') (h2 : IsUnit (2 : R)) (h : g ∈ rangeFilter H Λ ⊤) : g.map φ ∈ rangeFilter H Λ ⊤ :=
  let ⟨a, w, b, c⟩ := h; ⟨supLeMaxBoundMem φ h2 (fun _ _ => trivial) a, w, fun i j f => (congrArg φ (b i j f)).trans φ.map_zero, c⟩
end
theorem gMemTop_2 {K F : Type} [Field K] [Field F] (γ : TopSubringTopEquivLeftInvEqRightData H K) (ι : K →+* F) {g : FlipCondition n K} (h : g.map ι ∈ T H ⊤) : g ∈ T H ⊤ :=
  gMembership_11 (baseElim (Λ := ⊤) γ.d.hasFDerivAtIdentity) (subStrictBound γ ι (Decompositions.gMembership h))
theorem low : PadicFrobenius.SubringSubCondition_3 := fun n l H σ => σ.existsIsUnitFactorial.imp fun c h => ⟨h.1, fun Λ μ b F _ O v d ok k k1Impl k2Impl => by
  have γ : TopSubringTopEquivLeftInvEqRightData H O.toSubring := ⟨(h.2 c le_rfl _ ok.mvPolynomialIdentity).1, (h.2 c le_rfl _ ok.mvPolynomialIdentity).2⟩
  have δ := (γ.map (residue _)).d.toTwoFamGenSymData
  obtain ⟨M, m, rfl⟩ := Decompositions.gEqSubtype γ.d.two k1Impl
  obtain ⟨M', m', e⟩ := mulEqOne γ.d.toTwoFamGenSymData m
  have s : (residue _).mapMatrix M ∈ submoduleInProof_7 H _ (addSubgroupLam μ) := blockTriangularIff.1 fun i j f => (residue_eq_zero_iff _).2 ((isLocalRingIffValuation d _).2 (by
    have := k2Impl i j f
    rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val] at this))
  obtain ⟨u, u1, u', primrecGtUnpair, y, y1Impl, rfl⟩ := γ.x.xMemIntegralBound γ.d (ν := μ) m' ((isUnit_map_iff (residue _) _).1 (IsUnit.of_mul_eq_one
    (lead H μ ((residue _).mapMatrix M)) (by
      rw [leadIdentity, ← leadIdentity_3 (.inr (gMembership_3 s).2), ← map_mul, mul_eq_one_comm.1 e, map_one, subLeMvPolynomial])))
  have cn : ∀ {y u : FlipCondition n O.toSubring}, y ∈ G H (evalGt Λ μ) ⊤ → u ∈ mvPolynomialInProof_6 H Λ ⊤ μ → y ∈ submoduleInProof_7 H _ (addSubgroupLam μ) ∧ u ∈ submoduleInProof_7 H _ (addSubgroupLam μ) :=
    fun p q => ⟨monotoneInProof_6 (gMemSubmodule p) fun _ f => f.2.ge, γ.d.toTwoFamGenSymData.uMemSubmodule q⟩
  obtain ⟨z, z1Impl, z2Impl⟩ := invInv γ.d.toTwoFamGenSymData u1
  obtain ⟨z', powMemAddSubmonoid, finCasesExacts⟩ := invInv γ.d.toTwoFamGenSymData primrecGtUnpair
  obtain ⟨y', y2, hRLeY⟩ := mulEqOne γ.d.toTwoFamGenSymData y1Impl
  have f : (residue _).mapMatrix z = 1 := sub_eq_zero.1 (lBound (S := addSubgroupLam μ) (sub_mem (by
      rw [← left_inv_eq_right_inv (show y * u' * M * u = 1 from mul_eq_one_comm.1 (by
        rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e])) z2Impl, map_mul]
      exact mulMemSubmodule (fun i j f => (congrArg (residue _) (mulMemSubmodule (cn y1Impl primrecGtUnpair).1 (cn y1Impl primrecGtUnpair).2 (fun _ p _ q => add_mem p q) i j f)).trans
        (map_zero _)) s fun _ p _ q => add_mem p q) (diagonalMemSubmodule (zero_mem (addSubgroupLam μ)) _))
    ((mvPolynomialIffSubmodule δ).1 (topMembership_2 _ γ.d.two z1Impl)).2 fun v p q => by
      have : 0 ≤ v ⬝ᵥ μ := p
      have := q.2
      rw [dotProduct_neg] at this
      omega)
  obtain ⟨Z, a, rfl⟩ := existsElimSingle γ.d.toTwoFamGenSymData b u1
  have lo : ∀ {R : Type} [CommRing R] (φ : O.toSubring →+* R), SubmoduleCondition H μ Λ fun i => φ (Z i) := fun φ i z =>
    a i fun f => z ((congrArg φ f).trans φ.map_zero)
  refine ⟨_, lo O.toSubring.subtype, fun i => ?_, ?_⟩
  · have := congrArg (residue _).mapMatrix z2Impl
    rw [map_mul, f, mul_one, map_one, expIdentity_6 _ γ.d.two, ex, add_assoc, add_eq_left, sq] at this
    rw [div_eq_inv_mul, ← Units.val_inv_eq_inv_val]
    exact (isLocalRingIffValuation d _).1 ((residue_eq_zero_iff _).1 (congrFun (δ.inj (lBound (submoduleMembership_77 (lo _)) ((eq_neg_of_add_eq_zero_left this).symm ▸
      neg_mem (Submodule.smul_mem _ _ (mulMemSubmodule_3 (submoduleMembership_77 (lo _)) (submoduleMembership_77 (lo _))))) fun v p q => by
        rw [Set.mem_setOf] at p q
        omega)) i))
  rw [← expIdentity_6 _ γ.d.two, ← map_mul, left_inv_eq_right_inv (show M * ex H Z * (y * u') = 1 by
    rw [mul_assoc, ← mul_assoc _ y, e]) (mulEqOne_6 hRLeY finCasesExacts)]
  exact fun i j f => congrArg Subtype.val (blockTriangularIff.2 (mulMemSubmodule (cn y2 powMemAddSubmonoid).2 (cn y2 powMemAddSubmonoid).1 fun _ p _ q => add_mem p q) i j f)⟩

theorem algebIdentity : PadicFrobenius.ToSubringCondition_2 := fun ext _ finrankEqProd lo co s => by
  have σ := s.hH.1
  obtain ⟨ε, c1, ε0, finrankEqProd⟩ := finrankEqProd s
  obtain ⟨c2, -, lo⟩ := lo _ _ _ σ
  obtain ⟨c3Impl, -, co⟩ := co _ _ _ σ
  obtain ⟨c0, -, h0⟩ := σ.existsIsUnitFactorial
  obtain ⟨d, hd⟩ : ∃ d, d = s.s.N.factorial * ε.factorial := ⟨_, rfl⟩
  have d0 : 0 < d := hd ▸ by positivity
  obtain ⟨c, b1Impl, b2Impl, b3Impl⟩ : ∃ c, d ∣ c ∧ 2 * d ≤ c ∧ c0 + c1 + c2 + c3Impl + 2 * ε < c :=
    ⟨d * (c0 + c1 + c2 + c3Impl + 2 * ε + 2), dvd_mul_right _ _, by nlinarith, by nlinarith⟩
  refine ⟨c, by omega, fun p e mvPolynomialSubring hp Λ b ϱ B submoduleInProof_41 tor it valuationLePow => ?_⟩
  obtain ⟨F, E, hasImpl⟩ := ext p e ε ε0 (by omega)
  obtain ⟨t, t1, realInProof_38, tendstoGtAtTop, r, sz, nn⟩ := finrankEqProd p e mvPolynomialSubring (by omega) F E hasImpl Λ ϱ B tor valuationLePow
  subst mvPolynomialSubring
  obtain ⟨finsuppStrictBound, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20⟩ := hasImpl.base
  have pr := E.isDiscreteValuationRingNeTop.2.2.2.2.1
  have u : ∀ c < p, IsUnit (c.factorial : E.W.toSubring) := fun c f => isRelPrimeBind E (pr.coprime_iff_not_dvd.2 fun z =>
    (pr.dvd_factorial.1 z).not_gt f).symm
  have γ : TopSubringTopEquivLeftInvEqRightData e.H E.W.toSubring := ⟨(h0 c0 le_rfl _ (u _ (by omega))).1, (h0 c0 le_rfl _ (u _ (by omega))).2⟩
  have hBsInProof := (dotProductInProof E γ).d.toTwoFamGenSymData
  have finiteIndexInProof_23 := (equivFinInProof E γ).d.toTwoFamGenSymData
  have hMapMatrix := toSubringInProof_2 E γ
  have hEquivFinIdentity_2 := (equivFinInProof E γ).map F.subtype
  have φ := isUnitMemMaximalIdeal E.isDiscreteValuationRingNeTop.2.1
  have auxTerm : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => abs_le.2 (by have := e.hH.2.2 i; have := (e.s.w i).2; omega)
  have cc : ∀ g, e.C g = (g.map E.ι).map F.subtype := fun g => Matrix.ext fun _ _ => (finsuppStrictBound _).symm
  obtain ⟨r1, r2, addBound⟩ := mulIdentity_117 finiteIndexInProof_23 tendstoGtAtTop
  obtain ⟨t', -, t2⟩ := Decompositions.mulEqOne_12 t1
  have totalDegreeIffEval : ∀ j, e.DetTopCondition ϱ j → (realInProof_38⁻¹ * j.map E.ι * realInProof_38).map F.subtype = ϱ⁻¹ * e.C j * ϱ := fun j a => by
    rw [Matrix.map_mul, Matrix.map_mul, left_inv_eq_right_inv (oneIdentity_15 F.subtype addBound) (r.symm ▸ mulEqOne_6
      (mulIdentity_117 hEquivFinIdentity_2.d.toTwoFamGenSymData tor.1).2.1 t2), r, ← cc, ← mul_assoc, mul_assoc t', mul_assoc t', mul_assoc t', mulIdentity_144 a.2 t1,
      overEqLift (mul_eq_one_comm.1 t2)]
  have natDegreeLeIffCoeffEqZeroCoeffEq : ∀ j, e.DetTopCondition ϱ j → realInProof_38⁻¹ * j.map E.ι * realInProof_38 ∈ T e.H ⊤ := fun j a => gMemTop_2 (equivFinInProof E γ) F.subtype ((totalDegreeIffEval j a).symm ▸ a.2)
  have instLogDetMax : ∀ j, e.DetTopCondition ϱ j → j ∈ G e.H Λ ⊤ := fun j a => subStrictBound (dotProductInProof E γ) E.ι (by
    have := mul_mem (mul_mem tendstoGtAtTop (Decompositions.gMembership (natDegreeLeIffCoeffEqZeroCoeffEq j a))) r1
    rwa [mul_assoc realInProof_38⁻¹, overEqLift r2, mul_assoc _ realInProof_38, r2, mul_one] at this)
  have bs : b.map E.σ = b := submoduleExpSym.symm ▸ it.1
  obtain ⟨h, h1, ⟨k, k1Impl, k2Impl⟩, s1, s2, s3Impl, w, n1, y, y1Impl, y2, hRLeY⟩ := co Λ p ε _ _ E e.μ b realInProof_38 (by omega) auxTerm (by
    have := submoduleInProof_41.2
    rwa [inv_one, one_mul, Matrix.map_one _ (map_zero _) (map_one _), mul_one, ← w1Impl, ← w2Impl] at this) bs tendstoGtAtTop (natDegreeLeIffCoeffEqZeroCoeffEq b it) nn
  obtain ⟨h2, h3, h4⟩ := mulIdentity_117 hBsInProof h1
  have pp : ∀ j, e.DetTopCondition ϱ j → (∀ i, e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1) → PadicFrobenius.colIdentityMemValuationSubring E.O E.v (realInProof_38⁻¹ * j.map E.ι * realInProof_38) := by
    intro j a q i i'
    obtain ⟨δ, f⟩ := tEqDiagonal (natDegreeLeIffCoeffEqZeroCoeffEq j a)
    replace q : e.v.ν (δ i - 1 : F) < 1 := by simpa [← totalDegreeIffEval j a, f] using q i
    rw [f, ← diagonal_one, diagonal_sub, diagonal_apply]
    split_ifs
    · rw [div_eq_inv_mul, ← Units.val_inv_eq_inv_val]
      refine (isLocalRingIffValuation E.isDiscreteValuationRingNeTop.2.1 ⟨_, (submoduleInProof_20 _).2 q.le⟩).1 fun z => z.exists_right_inv.elim fun x z => ?_
      have : e.v.ν ((δ i - 1 : F) * (x.1 : F)) = e.v.ν 1 := congrArg (fun a : E.O => e.v.ν a.1) z
      rw [map_mul, map_one] at this
      exact (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) q ((submoduleInProof_20 _).1 x.2)).ne this
    · simp
  refine ⟨h, ⟨h1, k, w1Impl ▸ k1Impl, 1, one_mem _, by rw [mul_one, ← w2Impl, ← submoduleExpSym, k2Impl]⟩, fun i j => ?_, fun j a q =>
    ⟨_, w1Impl ▸ biSupMonoComapLe le_top (s2 j (instLogDetMax j a) (pp j a q)), by rw [mul_assoc, overEqLift h3]⟩, ⟨d * (p ^ d - 1),
      Nat.mul_pos d0 (Nat.sub_pos_of_lt (Nat.one_lt_pow d0.ne' pr.one_lt)), (Nat.mul_le_mul (Nat.lt_pow_self pr.one_lt).le
        (Nat.sub_le _ _)).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right pr.pos (by omega)),
      mul_dvd_mul (b1Impl.mul_right _) ((dvd_pow_self _ (by omega)).trans (Finset.dvd_prod_of_mem (fun i => (p ^ i - 1) ^ c)
        (Finset.mem_Icc.2 ⟨d0, by omega⟩))), _, w1Impl ▸ biSupMonoComapLe le_top s3Impl, by rw [overEqLift h3, submoduleExpSym, hd]⟩,
    powMemTop hEquivFinIdentity_2 e.v.σ tor.1 (tor.2.2 _ fun a => (e.v.fr a).1) ((hd ▸ dvd_mul_right _ _ : _ ∣ d).trans b1Impl), fun N => ?_⟩
  · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (show c1 * B + 1 ≤ c * (B + 1) by nlinarith)
    have := subringIff_6.1 (leAntisymmSubmoduleSystemEq (pow_mem (natCast_mem E.O.toSubring p) q) (mul_mem (subringIff_6 (M := (p : F) ^ (c1 * B) • realInProof_38).2 sz)
      (subringIff_6 (M := (p : F) • (realInProof_38⁻¹ * h.map E.ι)).2 s1))) i j
    rw [smul_mul_smul_comm, overEqLift r2, smul_smul, ← pow_succ, ← pow_add, add_comm, ← hq] at this
    rw [← w1Impl, ← E.int, map_mul, map_pow, map_natCast]
    exact this
  have overSpec_2 : ∀ a ∈ E.O.toSubring, (E.s : F →+* F) a ∈ E.O.toSubring := fun a => (E.iso a).1.2
  have mvPolynomialInProof_9 : ∀ a : F, E.s (a / E.v) = E.s a / E.v := fun a => by rw [map_div₀, E.overSpec.2.1]
  obtain ⟨g1, ⟨k, k1Impl, k2Impl⟩, w, n1, y, y1Impl, y2, q, q1Impl, q2Impl⟩ : e.matrixMvPolynomial_3 b N h ∈ G e.H Λ ⊤ ∧ (∃ k ∈ G e.H Λ E.W.toSubring,
      b * (e.matrixMvPolynomial_3 b N h).map E.σ = e.matrixMvPolynomial_3 b N h * (k * e.H.finrankEqSubmodule e.μ E.ϖ)) ∧ ∃ w ∈ rangeFilter e.H Λ ⊤, ∃ y ∈ G e.H Λ E.O.toSubring,
      PadicFrobenius.colIdentityMemValuationSubring E.O E.v y ∧ ∃ q, AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ q ∧ (e.matrixMvPolynomial_3 b N h).map E.ι * y = realInProof_38 * w * q := by
    induction N with
    | zero => exact ⟨h1, ⟨k, k1Impl, by rw [← k2Impl, mul_assoc]; exact (overEqLift h3 _).symm⟩, w, (equivFinInProof E γ).d.gMemRangeFilter n1, y, y1Impl, y2, _, hRLeY, by
        rw [mul_assoc _⁻¹]; exact (overEqLift (mulIdentity_117 finiteIndexInProof_23 (mul_mem tendstoGtAtTop n1.1)).2.1 _).symm⟩
    | succ N ih =>
      obtain ⟨g1, ⟨k, k1Impl, k2Impl⟩, w, n1, y, y1Impl, y2, q, q1Impl, q2Impl⟩ := ih
      rw [PadicFrobenius.Loc.matrixMvPolynomial_3, ← submoduleExpSym]
      refine ⟨mul_mem (instLogDetMax b it) (supLeMaxBoundMem (E.σ : e.K →+* e.K) hBsInProof.two (fun _ _ => trivial) g1),
        ⟨k.map E.σ, supLeMaxBoundMem (E.σ : e.K →+* e.K) hBsInProof.two (toSubringMembership E) k1Impl, by
          rw [mul_assoc, ← subalgebraToRingHomEq, ← Matrix.map_mul, ← Matrix.map_mul, ← k2Impl]⟩, _, rangeFilter.mul (rangeFilter.mul (rangeFilter.tor (natDegreeLeIffCoeffEqZeroCoeffEq b it))
          ((equivFinInProof E γ).d.gMemRangeFilter ⟨diffHj le_top (nn _ (.inl rfl)).1, (nn _ (.inl rfl)).2⟩)) (rangeFilterMembership (E.s : F →+* F) finiteIndexInProof_23.two n1),
        y.map E.s, supLeMaxBoundMem _ finiteIndexInProof_23.two overSpec_2 y1Impl, fun i j => ?_, q.map E.s, fun i j f => (congrArg E.s (q1Impl i j f)).trans (map_zero _), ?_⟩
      · have := (E.iso _).1.2 (y2 i j)
        rwa [mvPolynomialInProof_9, Matrix.sub_apply, map_sub, show E.s ((1 : FlipCondition _ F) i j) = _ from
          existsNeZeroInjective (Matrix.map_one E.s (map_zero _) (map_one _)) i j] at this
      · rw [Matrix.map_mul, CsImpl, mul_assoc, ← Matrix.map_mul, q2Impl]
        simp only [Matrix.map_mul, mul_assoc, overEqLift r2, RingHom.coe_coe]
  generalize e.matrixMvPolynomial_3 b N h = g at *
  have n2Impl := rangeFilter.mul (rangeFilter.tor t1) (rangeFilterMembership F.subtype finiteIndexInProof_23.two n1)
  refine ⟨_, rangeFilter.N hEquivFinIdentity_2.d.toTwoFamGenSymData n2Impl, ?_⟩
  rintro _ a ⟨z, z1Impl, rfl⟩ ⟨z', z2Impl, powMemAddSubmonoid⟩
  rw [← w1Impl] at z1Impl z2Impl
  obtain ⟨g2, -, continuousLinearMapInProof⟩ := mulIdentity_117 hBsInProof g1
  obtain ⟨k3, -, k4⟩ := mulIdentity_117 hBsInProof k1Impl
  obtain ⟨maxInProof, ofRealInv, hAddEqCastAdd⟩ := mulIdentity_117 finiteIndexInProof_23 y1Impl
  have finCasesExacts := toSubringMembership_2 E γ (γ.d.int (overEqLift continuousLinearMapInProof z ▸ mul_mem g2 a) (Decompositions.aMembership_3 γ.d.two z1Impl))
  have connInProof : e.H.finrankEqSubmodule e.μ E.ϖ * z.map E.σ * e.H.finrankEqSubmodule (-e.μ) E.ϖ = k⁻¹ * z * z' := by
    rw [← mul_one (_ * z'), ← powIdentity_13 (H := e.H) e.μ E.ϖ, ← mul_assoc, mul_assoc _ z', w2Impl, ← powMemAddSubmonoid, ← w2Impl, ← submoduleExpSym, Matrix.map_mul,
      Matrix.mul_inv_rev, mul_assoc _ b, ← mul_assoc b, k2Impl]
    simp only [mul_assoc, overEqLift continuousLinearMapInProof, overEqLift k4, overEqLift (mulIdentity_117 hBsInProof z1Impl).2.1]
  obtain ⟨Z, l1, l2Impl, expLeNorm⟩ := lo Λ e.μ auxTerm F E.O E.v E.isDiscreteValuationRingNeTop.2.1 ((mulEqOne_25 ((u c2 (by omega)).map (jW E))).imp fun _ f =>
    ⟨f.1, by simpa [mul_comm] using f.2⟩) _ (mul_mem maxInProof finCasesExacts) fun i j f => by
      have a1 := subringIff_6.1 ((submonoidEndIff.1 y2).cjImpl (mMemSubring hMapMatrix maxInProof) (mMemSubring hMapMatrix finCasesExacts)) i j
      have a2 := (E.int _).2 (mul_mem (Decompositions.aMembership_3 γ.d.two (connInProof ▸ mul_mem (mul_mem (biSupMonoComapLe le_top k3) z1Impl) z2Impl) i j)
        (((isUnitMemMaximalIdeal E.isDiscreteValuationRingNeTop.1).pow (-1 - (e.H.wt i ⬝ᵥ e.μ + e.H.wt j ⬝ᵥ -e.μ))).2 (by rw [dotProduct_neg]; omega)))
      rw [mulEqPow_8, mul_assoc, ← Units.val_mul, ← _root_.zpow_add, add_sub_cancel, map_mul, powIdentity_97, map_apply, ← E.overSpec.1] at a2
      replace a2 := mul_mem a2 ((φ.pow (ε - 1)).2 (by omega))
      rw [mul_assoc, ← Units.val_mul, ← _root_.zpow_add, show (ε : ℤ) * -1 + (ε - 1) = -1 by ring, _root_.zpow_neg_one,
        Units.val_inv_eq_inv_val, ← div_eq_mul_inv, ← mvPolynomialInProof_9] at a2
      convert sub_mem ((E.iso _).1.1 a2) a1 using 1
      rw [hAddEqCastAdd, one_mul, mul_one, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Units.val_inv_eq_inv_val, map_apply]
      ring
  refine ⟨fun i => F.subtype (Z i), fun i f => l1 i fun z => f ((congrArg _ z).trans (map_zero _)), fun i => ?_, ?_⟩
  · have v0 : 0 < e.v.ν (F.subtype E.v.1) := e.v.ν.pos ((map_ne_zero _).2 E.v.ne_zero)
    have : e.v.ν (F.subtype (Z i / E.v)) ≤ 1 := (submoduleInProof_20 _).1 (l2Impl i)
    rw [map_div₀, map_div₀, div_le_one v0] at this
    refine (pow_le_pow_left₀ (e.v.ν.nonneg _) this c).trans ((pow_le_pow_of_le_one v0.le ((submoduleInProof_20 _).1 φ.mem)
      (show ε ≤ c by omega)).trans_eq ?_)
    rw [← map_pow, ← map_pow, E.isDiscreteValuationRingNeTop.2.2.2.1, map_natCast, e.v.hp.2]
  rw [← mul_assoc ϱ, ← r, ← Matrix.map_mul, inv_eq_right_inv (oneIdentity_15 F.subtype (mulIdentity_117 finiteIndexInProof_23 (mul_mem tendstoGtAtTop n1.1)).2.1), cc,
    ← expIdentity_6 _ finiteIndexInProof_23.two, RingHom.mapMatrix_apply, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_mul (f := E.ι),
    ← overEqLift ofRealInv (z.map _), ← mul_assoc (g.map _), q2Impl, mul_assoc _ q, overEqLift (mulIdentity_117 finiteIndexInProof_23 (mul_mem tendstoGtAtTop n1.1)).2.2, mul_assoc]
  exact fun i j f => (congrArg F.subtype (blockTriangularIff.2 (mulMemSubmodule (blockTriangularIff.1 q1Impl) (blockTriangularIff.1 expLeNorm) fun _ p _ q => add_mem p q) i j f)).trans
    (map_zero _)
end PureShimura.ChevalleyGroups.TwoValMulTheory
