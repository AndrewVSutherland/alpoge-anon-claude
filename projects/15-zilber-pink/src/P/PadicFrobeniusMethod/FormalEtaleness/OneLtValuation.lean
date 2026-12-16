import P.PadicFrobeniusMethod.FormalEtaleness.PullBindCondition
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPowerSeriesTop
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R]
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
open IsLocalRing Polynomial
variable {Λ : LtImpl l} {p : ℕ}

theorem zEqOne {K F : Type} [Field K] [Field F] {W : ValuationSubring K} {σ : W →+* W} (w : IsLocalRingPrimeRegEqLocusData p σ) (f : K →+* F) (h : n + 1 < p)
    {M : FlipCondition n K} {z : F} {v} (v0 : v ≠ 0) (hvImpl : f.mapMatrix M *ᵥ v = z • v) (r : ℕ) (e : z ^ p ^ r = 1) : z = 1 := by
  have := Fact.mk w.hp
  have finrankEqSubmodule : ∀ i : ℕ, f.mapMatrix (M ^ i) *ᵥ v = z ^ i • v := fun i => i.rec (by simp) fun i ih => by
    rw [pow_succ', map_mul, ← mulVec_mulVec, ih, mulVec_smul, hvImpl, smul_smul, pow_succ]
  induction r with
  | zero => simpa using e
  | succ r ih =>
    refine ih (by_contra fun t => ?_)
    rw [pow_succ, pow_mul] at e
    replace finrankEqSubmodule := finrankEqSubmodule (p ^ r)
    generalize z ^ p ^ r = z, M ^ p ^ r = M at finrankEqSubmodule e t
    let _ := f.toAlgebra
    have E := cyclotomic_comp_X_add_one_isEisensteinAt p
    have m : ((cyclotomic p ℤ).comp (X + 1)).Monic := (cyclotomic.monic p ℤ).comp_X_add_C 1
    have d : ((cyclotomic p ℤ).comp (X + 1)).natDegree = p - 1 := by
      rw [natDegree_comp, natDegree_cyclotomic, Nat.totient_prime w.hp, ← C_1, natDegree_X_add_C, mul_one]
    have c0 : ((cyclotomic p ℤ).comp (X + 1)).coeff 0 = p := by simp [coeff_zero_eq_eval_zero, eval_comp]
    have z0 : aeval (z - 1) ((cyclotomic p ℤ).comp (X + 1)) = 0 := by
      have := (geom_sum_mul z p).trans (sub_eq_zero.2 e)
      simpa [aeval_comp, cyclotomic_prime, sub_eq_zero, t] using this
    generalize (cyclotomic p ℤ).comp (X + 1) = P at E m d c0 z0
    have m' := m.map (Int.castRingHom W)
    have i := m'.irreducible_iff_irreducible_map_fraction_map (K := K) |>.1 ((m'.isEisensteinAt_of_mem_of_notMem (maximalIdeal.isMaximal W).ne_top
      (fun {a} b => by
        rw [coeff_map, w.max, Ideal.mem_span_singleton]
        simpa using map_dvd (Int.castRingHom W) (Ideal.mem_span_singleton.1 (E.mem (m.natDegree_map (Int.castRingHom W) ▸ b)))) (by
        rw [coeff_map, c0, map_natCast, w.max, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        rintro ⟨b, hb⟩
        exact one_ne_zero ((map_one (residue W)).symm.trans (w.finrankBound.2 ⟨b, w.reg.left (by simpa [pow_two, mul_assoc] using hb)⟩)))).irreducible
      inferInstance m'.isPrimitive (by rw [m.natDegree_map]; omega))
    rw [Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ K)] at i
    have := natDegree_le_of_dvd (minpoly.dvd K (z - 1) (p := (M - 1).charpoly) (by
      rw [aeval_def, ← eval_map, ← charpoly_map, eval_charpoly]
      refine exists_mulVec_eq_zero_iff.1 ⟨v, v0, ?_⟩
      rw [show (M - 1).map (algebraMap K F) = f.mapMatrix (M - 1) from rfl, map_sub f.mapMatrix, map_one, sub_mulVec, sub_mulVec, finrankEqSubmodule, one_mulVec]
      ext; simp [mulVec_diagonal, sub_mul])) (charpoly_monic _).ne_zero
    rw [← minpoly.eq_of_irreducible_of_monic i (by rwa [aeval_map_algebraMap]) (m.map _), m.natDegree_map, charpoly_natDegree_eq_dim, Fintype.card_fin] at this
    omega
theorem powEqOne_22 {F : Type} [Field F] (V : ValuationSubring F) (hp : p.Prime) (idealSpan : (p : F) ∈ V.nonunits) {M : FlipCondition n F} (h : ∀ a b, ((M - 1) ^ n) a b ∈ V.nonunits)
    {z : F} {v} (v0 : v ≠ 0) (hvImpl : M *ᵥ v = z • v) {m : ℕ} (m0 : m ≠ 0) (e : z ^ m = 1) : ∃ r, z ^ p ^ r = 1 := by
  obtain ⟨z, rfl⟩ : ∃ y : V, y = z := ⟨⟨z, V.mem_of_valuation_le_one z ((pow_eq_one_iff_of_nonneg zero_le' m0).1
    ((map_pow V.valuation z m).symm.trans (by rw [e, map_one]))).le⟩, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : FlipCondition n V, V.subtype.mapMatrix A = (M - 1) ^ n := ⟨of fun a b => ⟨_, V.nonunits_subset (h a b)⟩, rfl⟩
  have finrankEqSubmodule : ∀ i : ℕ, (M - 1) ^ i *ᵥ v = (z.1 - 1) ^ i • v := fun i => i.rec (by simp) fun i ih => by
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, sub_mulVec, hvImpl, one_mulVec, pow_succ, mul_smul, sub_smul, one_smul]
  have d := congrArg (residue V) (V.subtype_injective (a₁ := (diagonal (fun _ => (z - 1) ^ n) - A).det) (a₂ := 0) (by
    rw [RingHom.map_det, map_zero, map_sub, hA]
    exact exists_mulVec_eq_zero_iff.1 ⟨v, v0, by rw [sub_mulVec, finrankEqSubmodule]; ext; simp [mulVec_diagonal]⟩))
  rw [RingHom.map_det, map_sub, show (residue V).mapMatrix A = 0 from Matrix.ext fun a b => (residue_eq_zero_iff _).2
    (V.coe_mem_nonunits_iff.1 (Set.mem_of_eq_of_mem (congrFun₂ hA a b) (h a b)))] at d
  have z1Impl : residue V z = 1 := sub_eq_zero.1 (by_contra fun t => by simp [t] at d)
  obtain ⟨r, b, b1Impl, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0 p hp.ne_one
  obtain ⟨s, t, f⟩ := Nat.Coprime.cast (R := ResidueField V) (hp.coprime_iff_not_dvd.2 b1Impl)
  rw [← map_natCast (residue V) p, (residue_eq_zero_iff _).2 (V.coe_mem_nonunits_iff.1 idealSpan), mul_zero, zero_add] at f
  refine ⟨r, congrArg Subtype.val (sub_eq_zero.1 ((mul_eq_zero.1 ((geom_sum_mul (z ^ p ^ r) b).trans
    (sub_eq_zero.2 ((pow_mul z _ b).symm.trans (Subtype.ext e))))).resolve_left fun o => right_ne_zero_of_mul_eq_one f ?_))⟩
  simpa [z1Impl] using congrArg (residue V) o
variable {k : Type} [Field k] (γ : StdIsUnitSepData H k) (δ : StdIsUnitSepKaData H k) (μ : subalgebraInProof_8 H k) {g g' t t' u : FlipCondition n k}
include γ δ μ
theorem StdIsUnitSepData.topPos_2 (hm : MvPolynomialIsHomogeneousCondition H.L g) (e : g * g' = 1) (p : g' ∈ intermediateFieldAlgebraicClosure H k Λ) (p' : g' ∈ intermediateFieldAlgebraicClosure H k (Λ : Set _)ᶜ) : ∃ r, 0 < r ∧ g ^ r ∈ G H Λ ⊤ := by
  have condInr : ∀ r : ℕ, g ^ r * g' ^ r = 1 := fun r => by rw [← Commute.mul_pow (e.trans (mul_eq_one_comm.1 e).symm), e, one_pow]
  choose w a a' s h using fun r : ℕ => γ.subMembership δ μ (.id k) (fun _ s s' h => ⟨s, s', h⟩) ((submoduleInProof_11 H k ⊤).pow_mem (x := g) ⟨hm, fun _ _ z => (z trivial).elim⟩ r).1
    (condInr r) (pow_mem p r) (pow_mem p' r)
  obtain ⟨i, j, lt, f⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun r b => w r (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt})
    (fun r b => existsSubmoduleMatrixImp (s r).mon (s r).inv b) (Set.Finite.pi' fun _ => Set.finite_range _)
  obtain ⟨y, y1Impl, -, y2⟩ := γ.mulEqOne (h i)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have := mul_mem y1Impl (h (i + r + 1))
  rw [← (SubMatrixRelEqCases.toPIdentity δ (existsSubmoduleMatrixImp (s i).mon (s i).inv) (s i) (show SubMatrixRelEqCases H (w i) (a (i + r + 1)) (a' (i + r + 1)) by
    rw [γ.hasFDerivAtIdentity.wIdentity_14 (congrFun f)]; exact s _)).2, add_assoc, pow_add, ← mul_assoc _ (g ^ i), ← mul_assoc, y2,
    one_mul] at this
  exact ⟨_, r.succ_pos, this⟩
theorem StdIsUnitSepData.existsMulIffSubmoduleMatrix (ht : t ∈ T H ⊤) (r : ∀ i, H.wt i ≠ 0 → t i i ≠ 1) (ht' : t' ∈ T H ⊤) (hu : u ∈ mvPolynomialInProof_6 H ⊤ ⊤ 1) (c : t' * u = u * t')
    (hg : g ∈ G H ⊤ ⊤) (e : g * t = t' * u * g) : ∃ w, ProjectiveVarietiesCondition H w g := by
  have mvPolynomialIff : ∀ {s s' a : FlipCondition n k}, s ∈ T H ⊤ → s' ∈ T H ⊤ → (∀ i, H.wt i ≠ 0 → s' i i ≠ 1) → a * s = s' * a → a ∈ intermediateFieldAlgebraicClosure H k {0} := fun {s s' a} p q r e =>
    mulIff_4.2 fun i j f o => by
      obtain ⟨y, -, rfl⟩ := Decompositions.coeffIff.1 p
      obtain ⟨d, rfl⟩ := tEqDiagonal q
      have := congrFun₂ e i j
      rw [Decompositions.logBound_4, mul_diagonal, diagonal_mul, show H.wt j = 0 from o, Decompositions.oneIdentity_16, Units.val_one, mul_one] at this
      exact by_contra fun z => r i f ((diagonal_apply_eq d i).trans ((mul_eq_right₀ z).1 this.symm))
  have r' : ∀ i, H.wt i ≠ 0 → t' i i ≠ 1 := by
    obtain ⟨a, a1, s, s1, v, v1, rfl⟩ := γ.submonoidEqMul (Decompositions.baseElim γ.hasFDerivAtIdentity) (Decompositions.baseElim γ.hasFDerivAtIdentity) hg
    obtain ⟨y, y1Impl, y2⟩ := Decompositions.mulIdentity_81 ht' (mul_mem hu a1)
    obtain ⟨a', a2, -, a3⟩ := γ.invInv a1
    obtain ⟨v', v2, v3, -⟩ := γ.invInv v1
    obtain ⟨q, q1Impl, q2Impl, q3Impl⟩ := mulEqOne_12 ht
    obtain ⟨z, z1Impl, z2Impl⟩ := Decompositions.mulIdentity_81 q1Impl v1
    obtain ⟨b, w, b1Impl, -⟩ := mul_mem (topLeSubmonoid ht') s1
    obtain ⟨b', w', b2Impl, -⟩ := mul_mem s1 (topLeSubmonoid ht)
    have f := δ.statement_eq_proof_type (γ.submoduleBound_2 b).1 (by simpa only [map_zero] using b1Impl.aevalIff_3 0) b' b2Impl (mul_mem a2 y1Impl) (mul_mem z1Impl v2) (by
      rw [mul_assoc a', ← mul_assoc y, ← y2, ← mul_one (t' * (u * a) * s), ← v3, ← mul_assoc _ v, ← mul_assoc t', mul_assoc (t' * u), mul_assoc (t' * u), ← e,
        ← mul_one z, ← q3Impl, ← mul_assoc z, ← z2Impl]
      simp only [mul_assoc, ← mul_assoc a', ← mul_assoc t q, a3, q2Impl, one_mul])
    obtain ⟨s2, w, s3Impl, -⟩ := s1
    obtain ⟨d, rfl⟩ := tEqDiagonal ht
    obtain ⟨d', rfl⟩ := tEqDiagonal ht'
    intro i hi
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Matrix.mul_apply.symm.trans (congrFun₂ (γ.mulEqOne s2).choose_spec.2.1 i i)).trans_ne (by simp))
    have := congrFun₂ f i j
    rw [mul_diagonal, diagonal_mul, mul_comm] at this
    rw [diagonal_apply_eq, mul_left_cancel₀ (left_ne_zero_of_mul hj) this, ← diagonal_apply_eq d]
    exact r j fun o => left_ne_zero_of_mul hj (s3Impl i j (by rwa [o, map_zero]))
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.idealMemAdjoin
  have q := (γ.lamIff.1 hu).1 h
  rw [show u *ᵥ h = h from funext fun a => (em (H.wt a = 0)).elim (γ.subMulVecSubEqZeroEq hu h0) fun f => by rw [mvPolynomialIff ht' ht' r' c.symm h h0 a f, h0 a f], hd] at q
  obtain rfl := γ.matrixEqOne_30 hu fun a b f => (d2 a b fun z => f (by rw [z, sub_self]; exact zero_mem (addSubgroupLam _))).mul_right_eq_zero.1 (by
    have := congrFun₂ q a b
    rw [mul_diagonal, diagonal_mul] at this
    linear_combination -this)
  obtain ⟨g', -, g1, g2⟩ := γ.mulEqOne hg
  rw [mul_one] at e
  exact γ.optionEquivLeftEqZero μ (γ.submoduleBound_2 hg).1 g1 (mvPolynomialIff ht ht' r' e) (mvPolynomialIff ht' ht r (by
    rw [← mul_one (g' * t'), ← g1, ← mul_assoc, mul_assoc g', ← e, ← mul_assoc, g2, one_mul]))
omit γ δ μ
theorem oneLtValuation (elimBound : PadicFrobenius.SubringCountableCondition) (reg : IsOfFinAddOrderLinearIndependent) : PowerSeriesExpansions.NumberFieldMvPolynomialCondition_2 := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.existsIsUnitFactorial_2
  obtain ⟨c', -, hr⟩ := existsIsUnitFactorial_4 reg s.hH.1
  refine ⟨c + s.s.N + 1, by omega, ?_⟩
  rintro p e rfl hp Λ _ j ϱ m m0 ⟨k, k1Impl, rfl⟩ ⟨t1, -, t3Impl⟩ ⟨-, b2Impl⟩ ⟨j1Impl, j2Impl⟩ hValuationSubringGtPowerSeries hPowerSeriesGt gcdCondition_10
  have w := elimBoundIdeal elimBound e
  obtain ⟨hLeRflIdentity_6, hCoprimeFactorialOfLt, -⟩ := hc e.W (w.mvPolynomialIdentity (w.hp.coprime_factorial_of_lt (by omega)))
  obtain ⟨γ, δ, μ, -⟩ := hc ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  obtain ⟨realInProof_38, r1, r2, addBound⟩ := γ.mulEqOne t1
  obtain rfl := inv_eq_right_inv r2
  have cjImpl : ∀ g, ϱ * (ϱ⁻¹ * g * ϱ) = g * ϱ := fun g => by rw [← mul_assoc, ← mul_assoc, r2, one_mul]
  have hTopEqBy_5 : e.C j ∈ G e.H ⊤ ⊤ := by
    rw [← mul_one (e.C j), ← r2, ← mul_assoc, ← cjImpl]; exact mul_mem (mul_mem t1 (gMembership j2Impl)) r1
  have nu : ∀ {a : ℂ}, e.v.ν a < 1 → a ∈ e.w.V.nonunits := fun {a} h => e.w.V.mem_nonunits_iff_or.2 ((eq_or_ne a 0).imp_right fun z f =>
    ((e.valuationLePow_2 _).1 f).not_gt (by rw [map_inv₀]; exact (one_lt_inv₀ (e.v.ν.pos z)).2 h))
  obtain ⟨J', LamAlgebraicNumbersCondition, NumberFieldIsCMCondition, IdealCondition⟩ := γ.mulEqOne (pow_mem hTopEqBy_5 m)
  have p1 : J' ∈ intermediateFieldAlgebraicClosure e.H ℂ Λ := fun y a i f => by_contra fun z => f (gcdCondition_10 _ (by
    rw [mulVec_mulVec, NumberFieldIsCMCondition, one_mulVec]; exact fun i z => by_contra fun f => z (a i f)) i z)
  have p2 : e.C j ^ m ∈ intermediateFieldAlgebraicClosure e.H ℂ Λ := fun y a => by
    obtain ⟨⟨v, v1⟩, v2⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (J'.mulVecLin.restrict p1) from fun a b f =>
      Subtype.ext (mulVec_injective_of_isUnit (γ.lieInProof_4 LamAlgebraicNumbersCondition).1 (congrArg Subtype.val f))) ⟨y, a⟩
    rwa [← show J' *ᵥ v = y from congrArg Subtype.val v2, mulVec_mulVec, NumberFieldIsCMCondition, one_mulVec]
  obtain ⟨r, tendstoGtAtTop, hG⟩ := γ.topPos_2 δ μ (γ.submoduleBound_2 (pow_mem hTopEqBy_5 m)).1 NumberFieldIsCMCondition p1 (γ.matrixInProof_78 (γ.submoduleBound_2 LamAlgebraicNumbersCondition).1 IdealCondition (by simp) p2)
  rw [← pow_mul] at hG
  let Ω := algebraicClosure ↥(e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)) ℂ
  have : IsAlgClosed Ω := (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed
  obtain ⟨hLeRflCastNeZero_2, hLeRflCastNeZero, coeffIffRange⟩ := hr c' le_rfl Ω (Nat.cast_ne_zero.2 c'.factorial_ne_zero).isUnit
  obtain ⟨f, f1⟩ : ∃ f : FlipCondition _ Ω, (algebraMap Ω ℂ).mapMatrix f = e.C j := ⟨of fun a b => ⟨_, Ω.algebraMap_mem ⟨(j a b).1, (j a b).2,
    (e.hK.1 _).symm.trans (congrArg Subtype.val (congrFun₂ j1Impl a b))⟩⟩, rfl⟩
  obtain ⟨h, h1, t, h2, u, h3, h4, h5⟩ := hLeRflCastNeZero_2.mvPolynomialEqMul_2 hLeRflCastNeZero (coeffIffRange Λ) (TwoValMulTheory.subStrictBound ⟨hLeRflCastNeZero_2, hLeRflCastNeZero⟩ (algebraMap Ω ℂ) (g := f ^ (m * r))
    (show (algebraMap Ω ℂ).mapMatrix _ ∈ _ by rwa [map_pow, f1]))
  obtain ⟨h', h6Impl, h7, -⟩ := hLeRflCastNeZero_2.mulEqOne h1
  have a1 := mapMatrixMemTop (algebraMap Ω ℂ) hLeRflCastNeZero_2.two h1
  have a2 := mapMatrixMemTop (algebraMap Ω ℂ) hLeRflCastNeZero_2.two h6Impl
  have a3 := congrArg (algebraMap Ω ℂ).mapMatrix h7
  have a4Impl : ∀ a b, IsAlgebraic _ ((algebraMap Ω ℂ).mapMatrix h' a b) := fun a b => mem_algebraicClosure_iff.1 (h' a b).2
  have x1 := mul_mem (biSupMonoComapLe le_top a1) t1
  obtain ⟨ω, x2Impl⟩ := γ.existsMulIffSubmoduleMatrix δ μ (pow_mem j2Impl (m * r)) (fun i hi z => hValuationSubringGtPowerSeries i hi (by
      obtain ⟨d, hd⟩ := tEqDiagonal j2Impl
      obtain ⟨a, ha⟩ := Decompositions.valueNeZero_27 r2 i
      have v0 : ϱ *ᵥ Pi.single i 1 ≠ 0 := fun o => ha (by simpa using congrFun o a)
      have hvImpl : e.K.subtype.mapMatrix j *ᵥ ϱ *ᵥ Pi.single i 1 = d i • ϱ *ᵥ Pi.single i 1 := by
        rw [mulVec_mulVec, ← mulVec_smul, ← Decompositions.diagonalEqSingle, mulVec_mulVec, ← hd, cjImpl]; rfl
      rw [hd, diagonal_pow, diagonal_apply_eq] at z
      obtain ⟨q, hq⟩ := powEqOne_22 e.w.V w.hp (nu (e.v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast w.hp.one_lt)))) (fun a b => by
        rw [← map_one e.K.subtype.mapMatrix, ← map_sub, ← map_pow]; exact nu (hPowerSeriesGt a b)) v0 hvImpl (Nat.mul_pos m0 tendstoGtAtTop).ne' z
      rw [hd, diagonal_apply_eq, zEqOne w e.K.subtype (by omega) v0 hvImpl q hq])) (mapMatrixMemTop_3 (algebraMap Ω ℂ) h2) (Decompositions.submonoidClosureLe (P := (· ∈ mvPolynomialInProof_6 e.H ⊤ ⊤ 1)) (one_mem _) (fun _ _ a _ _ => Decompositions.mvPolynomialMembership_7 trivial a.2 trivial)
      (fun _ _ => mul_mem) (mapMatrixMemTop_2 (algebraMap Ω ℂ) hLeRflCastNeZero_2.two h3))
    (by rw [← map_mul, h5, map_mul]) x1 (by
      rw [mul_assoc, (SemiconjBy.pow_right (cjImpl _) _).eq, ← f1, ← map_pow, ← mul_assoc, ← map_mul, h4, map_mul, map_mul, mul_assoc])
  rw [map_mul, map_one] at a3
  generalize (algebraMap Ω ℂ).mapMatrix h = h, (algebraMap Ω ℂ).mapMatrix h' = h' at a1 a2 a3 a4Impl x1 x2Impl
  have powBoundInProof_2 := Decompositions.mulEqOne_6 a3 r2
  have it : ∀ g, ϱ⁻¹ * g * ϱ ∈ T e.H ⊤ → h * g * h' ∈ T e.H ⊤ := fun g a => by
    have := mulMemTop (Λ := ⊥) (Λ' := ⊥) δ (γ.submoduleBound_2 x1).1 powBoundInProof_2 x2Impl (existsSubmoduleMatrixImp x2Impl powBoundInProof_2) (by simp) (gMembership a)
    rw [mul_assoc h, cjImpl, mul_assoc h, mul_assoc g, ← mul_assoc ϱ, r2, one_mul, ← mul_assoc] at this
    exact sup_le le_rfl (monotoneLe fun i p q => (p q).elim) this
  refine ⟨⟨k, Decompositions.StdIsUnitSepKaData.int (O := e.W) hCoprimeFactorialOfLt ?_ (aMembership_3 (A := e.W.toSubring) hCoprimeFactorialOfLt.two k1Impl), rfl⟩, h', ⟨a2, a4Impl, fun τ o => ?_⟩,
    fun g a => ⟨a.1, (inv_eq_left_inv a3).symm ▸ it _ a.2⟩⟩
  · rw [← mul_one k, ← Decompositions.powIdentity_13 (H := e.H) e.μ e.ϖ, ← mul_assoc]
    refine mul_mem (TwoValMulTheory.subStrictBound ⟨hLeRflIdentity_6.map e.W.subtype, hCoprimeFactorialOfLt.map e.W.subtype⟩ e.K.subtype ?_) (gMembership (Decompositions.subringMembership_5 _ _))
    have := mul_mem (mul_mem a2 (gMembership (it _ b2Impl))) a1
    rwa [mul_assoc, mul_assoc, mul_eq_one_comm.1 a3, mul_one, ← mul_assoc, mul_eq_one_comm.1 a3, one_mul] at this
  obtain ⟨-, v, v1, -⟩ := δ.gMemRangeFilter (t3Impl τ o)
  have y1Impl := mul_mem a1 (mapMatrixMemTop τ.toRingHom γ.two a2)
  have y2 := (x2Impl.mul v1).mul (mapMatrixInProof_4 τ.toRingHom (x2Impl.fderivIdentity powBoundInProof_2))
  rw [mul_assoc h, ← mul_assoc ϱ, r2, one_mul, mul_assoc, show ϱ.map τ = τ.toRingHom.mapMatrix ϱ from rfl, ← map_mul, ← mul_assoc ϱ, r2, one_mul] at y2
  rw [inv_eq_left_inv a3]
  exact ⟨y1Impl, fun a b => let ⟨i, q, _⟩ := y2.ex γ.toTwoFamGenSymData y1Impl a; ⟨i, y2.scalarColumnImage b q⟩⟩

end PureShimura.ChevalleyGroups
