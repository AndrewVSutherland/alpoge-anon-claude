import P.MumfordTateHeights.SymplecticBlockEmbeddings.DiagonalConstMulVecTraceEqSumRootsCharpoly
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.RootSetOne
import P.SiegelThetaBounds.ThetaNullValues.SubIffHscalarCondition
import P.MumfordTateHeights.SymplecticBlockEmbeddings.Hscalar
import P.MumfordTateHeights.SymplecticBlockEmbeddings.LieToR
import P.PureShimuraVarieties.AdelicGaloisAction.Cardinal

set_option autoImplicit false
noncomputable section
namespace PureShimura.IdealMvPolynomialCondition_12
open Module IntermediateField NumberField
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction)
open SpecialPointFrobenius (One valuationSubringArithmeticAction)
open Top (dualNumber)
variable {Y : Set ℂ} {M : ℕ}

theorem ext' (K : dualNumber) [FiniteDimensional ℚ K] (ι : K →ₐ[ℚ] ℂ) : ∃ σ : valuationSubringArithmeticAction, ∀ a : K, σ a = ι a :=
  (SiegelModularVarieties.F.cardinalInProof K.toSubfield (finBasis ℚ K).equivFun.injective.countable).1 ι.toRingHom
def SubalgebraInsertCondition (Y : Set ℂ) : Prop := ∀ σ : valuationSubringArithmeticAction, ∀ a ∈ Y, σ a ∈ Y
def ValuationSubringIdealCondition (Y : Set ℂ) (M : ℕ) : Prop := 0 < M ∧ ∀ (l : ℕ) (O : ValuationSubring ℂ) σ, l.Prime → O.valuation l < 1 → SiegelModularVarieties.GaloisOrbitLemmas.IsAlgebraicValuationCondition O σ →
  ¬ l ∣ M → ∀ a ∈ Y, σ a = a
theorem valuationLtOne_6 {O σ} (h : SiegelModularVarieties.GaloisOrbitLemmas.IsAlgebraicValuationCondition O σ) {a : ℂ} (i : IsIntegral ℤ a) : O.valuation (σ a - a) < 1 :=
  h a (i.tower_top (A := ℚ)).isAlgebraic (xMemO O i)
theorem valuationIdentity_50 (f : Y.Finite) (s : SubalgebraInsertCondition Y) (h : ∀ a ∈ Y, IsAlgebraic ℚ a) : ∃ M, ValuationSubringIdealCondition Y M :=
  (valuationEqA f h).imp fun M e => ⟨e.1, fun l O σ p v i d a m => ((e.2 a m).2 _ (s σ a m) O (by
    simpa using valuationLtOne_6 i (e.2 a m).1)).resolve_left fun t => d (p.dvd_of_dvd_pow (Int.natCast_dvd_natCast.1 (valuationEqOne O p v t)))⟩
theorem oneLtLog (f1 : ThetaFunctions.hcoordEach) (morSubalgebraEndGt : SiegelModularVarieties.GaloisOrbitLemmas.IntermediateFieldIsAlgClosed) (zMod_10 : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldPrimeCondition) (ch : E.EqvSymCondition) (pl : ToMonoidHomUnderTheory.ValuationSubringComapCondition) (m : ℕ) : ∃ c : ℕ, ∀ Y M, Y.Finite →
    Y.ncard ≤ m → SubalgebraInsertCondition Y → ValuationSubringIdealCondition Y M → FiniteDimensional ℚ (adjoin ℚ Y) ∧ IsGalois ℚ (adjoin ℚ Y) ∧ ∀ r, 0 < r → ∃ p,
      (¬ p ∣ M ∧ ∃ v : MatrixSubmoduleArithmeticAction p, One v (adjoin ℚ Y)) ∧ 0 < p ∧ ¬ p ∣ r ∧ (p : ℝ) ≤ (Real.log M + Real.log r + 2) ^ c := by
  classical
  obtain ⟨c, ch⟩ := ch
  obtain ⟨c', morSubalgebraEndGt⟩ := morSubalgebraEndGt
  refine ⟨((m + 1) ^ m + ((m + 1) ^ m) ^ c' + 1 + 1) * c, fun Y M f hm s ⟨M0, u⟩ => ?_⟩
  have := f.fintype
  obtain ⟨k, _, -, k1Impl, k2Impl⟩ := f1 ⊥ Y Subtype.val (Fintype.piFinset fun _ => Y.toFinset) fun σ _ =>
    Fintype.mem_piFinset.2 fun a => Set.mem_toFinset.2 (s σ a a.2)
  have le : adjoin ℚ Y ≤ k := adjoin_le_iff.2 fun a m => k2Impl ⟨a, m⟩
  have : FiniteDimensional ℚ (adjoin ℚ Y) := .of_injective (inclusion le).toLinearMap (inclusion_injective le)
  have dg : (finrank ℚ (adjoin ℚ Y) : ℝ) ≤ ((m + 1) ^ m : ℕ) := Nat.cast_le.2 ((finrank_le_of_le_right le).trans (k1Impl.trans (by
    rw [IntermediateField.finrank_bot, one_mul, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Set.toFinset_card,
      Set.fintypeCard_eq_ncard]
    exact (Nat.pow_le_pow_left (Nat.le_succ_of_le hm) _).trans (Nat.pow_le_pow_right m.succ_pos hm))))
  refine ⟨this, isGaloisInProof_2 _ fun ι a => ?_, fun r tendstoGtAtTop => ?_⟩
  · obtain ⟨σ, e⟩ := ext' _ ι
    exact e a ▸ adjoin_le_iff (T := (adjoin ℚ Y).comap σ.toRingHom.toRatAlgHom).2 (fun b m => subset_adjoin ℚ Y (s σ b m)) a.2
  have : NumberField (adjoin ℚ Y) := {}
  have natDegreeBound : ∀ l : ℕ, l.Prime → (l : ℤ) ∣ discr (adjoin ℚ Y) → l ∣ M := fun l p d => by_contra fun z =>
    let ⟨O, σ, a, b, x, x1, x2Impl⟩ := zMod_10 _ l p d
    x2Impl (adjoin_le_iff (T := ((σ.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q)).2
      (u l O σ p a b z) x1)
  generalize adjoin ℚ Y = L at *
  obtain ⟨p, Q, p1, p2, q1Impl, q2Impl, q3Impl, p3Impl⟩ := ch L L 1 (M * r) (mul_pos M0 tendstoGtAtTop)
  obtain ⟨v, v1, -, -, v2⟩ := pl L L (algebraMap L ℂ) 1 p Q p1 (fun z => p2 ((natDegreeBound p p1 z).mul_right r)) q1Impl q2Impl q3Impl
  refine ⟨p, ⟨fun z => p2 (z.mul_right r), v, v1, fun a m => v2 ⟨a, m⟩⟩, p1.pos, fun z => p2 (z.mul_left M), p3Impl.trans ?_⟩
  have d1 := morSubalgebraEndGt L
  rw [← Real.log_prod fun l a => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors a).ne', ← Nat.cast_prod] at d1
  have d2 := d1.trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) dg c') (Real.log_le_log (Nat.cast_pos.2 (Finset.prod_pos
    fun l a => Nat.pos_of_mem_primeFactors a)) (Nat.cast_le.2 (Nat.le_of_dvd M0 (Finset.prod_primes_dvd M
      (fun l a => (Nat.prime_of_mem_primeFactors a).prime) fun l a => natDegreeBound l (Nat.prime_of_mem_primeFactors a)
        (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors a)))))) (Real.log_natCast_nonneg _) (by positivity))
  have d3 : 0 ≤ Real.log |(discr L : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have l1 := Real.log_natCast_nonneg M
  have l2Impl := Real.log_natCast_nonneg r
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 M0.ne') (Nat.cast_ne_zero.2 tendstoGtAtTop.ne'), pow_mul, pow_succ _ (_ + 1)]
  refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right (cardLeM (by linarith) _) (by linarith))) c
  generalize (m + 1) ^ m = e at *
  push_cast
  have : (0 : ℝ) ≤ e := e.cast_nonneg
  have : (0 : ℝ) ≤ e ^ c' := by positivity
  nlinarith
theorem starIdentity (finrankPosTransLe : SiegelModularVarieties.MumfordTateBounds.AddValuationWithTopCondition) (f1 : ThetaFunctions.hcoordEach) (morSubalgebraEndGt : SiegelModularVarieties.GaloisOrbitLemmas.IntermediateFieldIsAlgClosed) (zMod_10 : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldPrimeCondition) (ch : E.EqvSymCondition) (pl : ToMonoidHomUnderTheory.ValuationSubringComapCondition) (m : ℕ) : ∃ c : ℕ, ∀ Y M,
    Y.Finite → Y.ncard ≤ m → SubalgebraInsertCondition Y → ValuationSubringIdealCondition Y M → FiniteDimensional ℚ (adjoin ℚ Y) ∧ IsGalois ℚ (adjoin ℚ Y) ∧ ∀ k : dualNumber,
      FiniteDimensional ℚ k → ∃ (p p' : ℕ) (v : MatrixSubmoduleArithmeticAction p) (v' : MatrixSubmoduleArithmeticAction p'), p ≠ p' ∧ (¬ p ∣ M ∧ One v (adjoin ℚ Y)) ∧
        (¬ p' ∣ M ∧ One v' (adjoin ℚ Y)) ∧ (∀ a ∈ k, v.σ a = v'.σ a) ∧ p * p' ≤ (⌈Real.log M⌉₊ + finrank ℚ k + 2) ^ c := by
  obtain ⟨c, h⟩ := oneLtLog f1 morSubalgebraEndGt zMod_10 ch pl m
  obtain ⟨b, g⟩ := finrankPosTransLe.2 c
  refine ⟨b + b, fun Y M f hm s u => (h Y M f hm s u).imp_right (.imp_right fun h k _ => ?_)⟩
  obtain ⟨t, t1, t2⟩ := lNeCard g (Real.log_natCast_nonneg M) h _ (le_refl (finrank ℚ k + 1))
  choose v hvImpl using fun p : t => (t2 p p.2).1.2
  obtain ⟨p, p', d, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun p : t => (v p).σ.toRingHom.toRatAlgHom.comp k.val)
    (by rw [AlgHom.card, Fintype.card_coe, t1]; exact Nat.lt_succ_self _)
  exact ⟨p, p', v p, v p', Subtype.coe_ne_coe.2 d, ⟨(t2 p p.2).1.1, hvImpl p⟩, ⟨(t2 p' p'.2).1.1, hvImpl p'⟩,
    fun a m => AlgHom.congr_fun e ⟨a, m⟩, (Nat.mul_le_mul (t2 p p.2).2.2 (t2 p' p'.2).2.2).trans_eq (pow_add _ _ _).symm⟩
end PureShimura.IdealMvPolynomialCondition_12
