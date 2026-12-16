import P.PadicFrobeniusMethod.PadicCompleteAlgebras.IdealSpan
import P.PadicFrobeniusMethod.PadicCompleteAlgebras.ToEPad
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.adjoinFiniteDimensional
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices Dt MvPowerSeries
open Lie (IsUnitCondition)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open Ideal (mem_span_singleton)
variable {p : ℕ} {A : Type} [CommRing A]
section
variable {n l N : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ ν : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {g u x : FlipCondition n A}
theorem gIdentity_4 (r : IsRegular (p : A)) (h : mvPolynomialInProof_6 p H Λ N x) (e : g * x = u * x) : g = u := h.2.1.elim fun y k =>
  gIdentity_2 (r.pow (2 * N)) (by rw [← mul_one g, ← mul_one u, ← mul_smul_comm, ← mul_smul_comm, ← k, ← mul_assoc, e, mul_assoc])
theorem mulEqPow_46 (r : IsRegular (p : A)) (h : mvPolynomialInProof_6 p H Λ N x) : ∃ y, y * x = (p : A) ^ (2 * N) • 1 := h.2.1.imp fun y k =>
  gIdentity_2 (isRegularDet r h) (by
    rw [← one_mul (y * x), ← smul_mul_assoc, smul_comm x.det, ← adjugate_mul, mul_assoc, ← mul_assoc x, k, smul_mul_assoc, one_mul,
      mul_smul_comm])
theorem mulAssocMulSmulComm (r : IsRegular (p : A)) (h : mvPolynomialInProof_6 p H Λ N x) (k : mvPolynomialInProof_6 p H Λ N (g * x)) : L.MvPolynomialIsHomogeneousCondition H.L g := fun v => by
  obtain ⟨y, e⟩ := h.2.1
  have := k.1 (y *ᵥ v)
  rw [mul_assoc, ← mul_smul_comm, h.1, ← mulVec_mulVec _ g, mulVec_mulVec v, e, ← mul_assoc, ← mul_assoc] at this
  refine gIdentity_2 (r.pow (2 * N)) ?_
  simpa only [smul_mulVec, one_mulVec, mulVec_smul, L.matrixMapSmulEq, mul_smul_comm, smul_mul_assoc] using gIdentity_4 r h this
theorem conj (P : IsRegularIsAdicCompleteCondition p A) (h : mvPolynomialInProof_6 p H ⊤ (2 * N) x) (a : IsUnitCondition H.L u) (c : affineHeightIdeal p (4 * N + 1) u 1) : ∃ g, IsUnitCondition H.L g ∧ g * x = x * u := by
  obtain ⟨y, e⟩ := mulEqPow_46 P.1 h
  choose v hvImpl using fun i j => mem_span_singleton.1 (c i j)
  obtain rfl : u = 1 + (p : A) ^ (4 * N + 1) • of v := eq_add_of_sub_eq' (Matrix.ext hvImpl)
  have k : (1 + (p : A) • (x * of v * y)) * x = x * (1 + (p : A) ^ (4 * N + 1) • of v) := by
    rw [add_mul, mul_add, smul_mul_assoc, mul_assoc, e, mul_smul_comm, mul_smul_comm, smul_smul, one_mul, mul_one, mul_one, ← pow_succ',
      show 2 * (2 * N) = 4 * N by ring]
  exact ⟨_, ⟨(isUnit_iff_isUnit_det _).2 (isUnitInProof_2 P.2 isUnit_one (by
    rw [det_one_add_smul, add_assoc, add_sub_cancel_left]
    exact dvd_add (dvd_mul_left _ _) ((dvd_pow_self _ two_ne_zero).mul_left _))), mulAssocMulSmulComm P.1 h (k ▸ valuationIdentity_14 h (mvPolynomialInProof_100 (coeffGt a)))⟩, k⟩
theorem mvPolynomialGtToNat (h : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) : mvPolynomialInProof_6 p H ⊤ N (diagonal fun i => (p : A) ^ (N - H.wt i ⬝ᵥ ν).toNat) := by
  simp only [abs_le] at h
  refine ⟨fun x => ?_, ⟨diagonal fun i => (p : A) ^ (N + H.wt i ⬝ᵥ ν).toNat, ?_⟩, fun _ _ _ => trivial⟩
  · rw [← smul_mul_assoc, ← diagonal_smul]
    refine matrixMembership (μ := ν) _ _ _ (fun q i j e => ?_) x
    have := h q; have := h i; have := h j
    rw [Pi.smul_apply, smul_eq_mul, ← pow_add, ← pow_add]; congr 1; omega
  · rw [diagonal_mul_diagonal, smul_one_eq_diagonal]
    congr 1; funext i
    have := h i
    rw [← pow_add]; congr 1; omega
theorem mvPolynomialInProof_370 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) : mvPolynomialInProof_6 p H ⊤ (2 * N) (sumSubDistribSubEqAddNegGt p H μ N ν A) :=
  mvPolynomialGtToNat (N := 2 * N) (ν := ν + (N : ℤ) • μ) fun i => by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (w i) (Int.natCast_nonneg N)
    rw [abs_mul, Nat.abs_cast]; push_cast; linarith [h i]
theorem supLeSubmodule (h : g ∈ ChevalleyGroups.G H (ChevalleyGroups.evalGt ⊤ μ) ⊤) : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g :=
  (sup_le (c := (⟨⟨{g | AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g}, mulEqSubmodule⟩, submoduleInProof_18.oneApplyNeAckMembership⟩ : Submonoid (FlipCondition n A))) (fun _ t => (gEqDiagonal t).elim fun d e => e ▸ diagonalInProof d)
    (Submonoid.closure_le.2 (by
      rintro _ ⟨i, -, m, a, -, rfl⟩
      have f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (ad H.L A (Pi.single i 1)) := blockTriangularIff.2 (submoduleInProof_32.ad fun j u => by
        obtain rfl : j = i := by_contra fun k => u (Pi.single_eq_of_ne k _)
        exact (show H.wt j ⬝ᵥ μ = 0 from m.2).ge)
      intro j k q
      simp only [ChevalleyGroups.x, Matrix.add_apply, Matrix.smul_apply, sq, f j k q, mulEqSubmodule f f j k q, submoduleInProof_18.oneApplyNeAckMembership j k q, smul_zero, add_zero]))) h
end
def SubalgebraEvalGtCondition : Prop := CharZeroCondition_3 fun {p} e _ => (∀ g ∈ ChevalleyGroups.G e.H (ChevalleyGroups.evalGt ⊤ e.μ) (⊤ : Subring e.W), IsUnitCondition e.H.L g) ∧
  (∀ g ∈ EvalCondition_2 e.H e.μ e.toRingHomSubtype, ∃ g' ∈ EvalCondition_2 e.H e.μ e.toRingHomSubtype, g * g' = 1) ∧ ∀ N, ∀ x ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N, mvPolynomialInProof_6 p e.H ⊤ (2 * N) x ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ x
theorem relImp (w : SubringCountableCondition) (rel : ChevalleyGroups.MvPolynomialCardCondition) : SubalgebraEvalGtCondition := fun s => (rel _ _ s.H s.hH.1).imp fun c h => ⟨h.1, fun p e u l => by
  subst u
  obtain ⟨a, b, k⟩ := Nat.Coprime.cast (R := e.W) (e.v.hp.1.coprime_factorial_of_lt l)
  obtain ⟨d, o⟩ := (isUnit_of_mul_isUnit_right (isUnitInProof_2 (valuationSubringInProof_3 w e).2.1.2 isUnit_one ⟨-a, by linear_combination k⟩ :
    IsUnit (b * c.factorial))).exists_left_inv
  have r := (h.2 (ChevalleyGroups.evalGt ⊤ e.μ) e.W ⊤ ⟨d, trivial, o⟩).2.1
  refine ⟨fun g m => (r g m).1, fun g m => (r g m.1).2.2.imp fun g' q => ⟨⟨q.1, (r g m.1).1.1.mul_left_cancel ?_⟩, q.2⟩, ?_⟩
  · rw [q.2, ← m.2, ← Matrix.map_mul, q.2, Matrix.map_one _ (map_zero _) (map_one _)]
  · rintro N _ ⟨ν, g, m, q, rfl⟩
    exact ⟨valuationIdentity_14 (mvPolynomialInProof_370 (singleEqAdd e.tosubmoduleInProof_7) q) (mvPolynomialInProof_100 (coeffGt (r g m.1).1)), mulEqSubmodule (diagonalInProof _) (supLeSubmodule m.1)⟩⟩

variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {α β : FlipCondition D.n ℚ} {d k M N : ℕ}
theorem zeroLocusSubsetClosure {x : ℚ} (c : d.Coprime p) (h : ((d * k : ℕ) * x).den = 1) (u : ∀ q : primesSubringMonomial p, ‖(x : ℚ_[q.1.1])‖ ≤ 1) : (k * x).den = 1 := by
  by_contra n
  obtain ⟨q, hq, natDegreeBound⟩ := Nat.exists_prime_and_dvd n
  have d0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun z => (mvPolynomialIsHomogeneous (p := p)).ne_one (by simpa [z] using c)
  have := Rat.den_dvd ((d * k : ℕ) * x).num d
  rw [Rat.divInt_eq_div, (Rat.den_eq_one_iff _).1 h, Nat.cast_mul, mul_assoc, Int.cast_natCast, mul_div_cancel_left₀ _ d0] at this
  refine denDivisibility (p := p) (q := ⟨⟨q, hq⟩, fun z => hq.ne_one (Nat.eq_one_of_dvd_coprimes c ?_ ?_)⟩) ?_ natDegreeBound
  · exact natDegreeBound.trans (Int.natCast_dvd_natCast.1 this)
  · exact dvd_of_eq z
  · rw [Rat.cast_mul, norm_mul, Rat.cast_natCast]; exact mul_le_one₀ (normLeHouse _ _) (norm_nonneg _) (u _)
theorem addIffPosOfMulPosLeft (c : d.Coprime p) (h : DenEqvCondition D D (d * k) α) (u : matrixInProof_10 p α ∈ existsSingle D p M) : DenEqvCondition D D k α := by
  have v := iffSubZeroCastOne.1 u.2.2
  rw [matrixIdentity_45 h] at v
  obtain ⟨a, b, c1, c2, c3Impl, ofNatCond⟩ := addIff_2.1 h
  exact addIff_2.2 ⟨Nat.pos_of_mul_pos_left a, b, c1, c2, isIntegralIffPolynomial.1 fun i j => zeroLocusSubsetClosure c (isIntegralIffPolynomial.2 c3Impl i j) fun q => existsSingleNormNonneg u i j,
    isIntegralIffPolynomial.1 fun i j => zeroLocusSubsetClosure c (isIntegralIffPolynomial.2 ofNatCond i j) fun q => v q i j⟩
theorem idealInclusion (D : Dt) (L j : ℕ) : ∃ κ : FlipCondition D.n (ZMod L) → FlipCondition D.n (expAevalIdentity p), (∀ i, κ i ∈ existsSingle D p 3) ∧
    ∀ α, DenEqvCondition D D (p ^ j) α → matrixInProof_10 p α ∈ existsSingle D p 3 → ∃ i, SubfieldCoprimeCondition L (matrixInProof_10 p α) (κ i) := by
  have : ∀ i : FlipCondition D.n (ZMod L), ∃ κ ∈ existsSingle D p 3, ∀ α B, SubgroupZModCondition.isAlgebraicIff B = ((p ^ j : ℕ) : ℚ) • α → matrixInProof_10 p α ∈ existsSingle D p 3 → B.map Int.cast = i →
      SubfieldCoprimeCondition L (matrixInProof_10 p α) κ := fun i => by
    by_cases h : ∃ α B, SubgroupZModCondition.isAlgebraicIff B = ((p ^ j : ℕ) : ℚ) • α ∧ matrixInProof_10 p α ∈ existsSingle D p 3 ∧ B.map Int.cast = i
    · obtain ⟨β, B', b1Impl, b2Impl, b3Impl⟩ := h
      refine ⟨_, b2Impl, fun α B a1 _ a3 => matrixInProof_124 mvPolynomialIsHomogeneous ?_⟩
      choose t ht using fun r s => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).1 (congrFun₂ (b3Impl.trans a3.symm) r s)
      refine ⟨j, of t, ?_⟩
      rw [smul_sub, ← Nat.cast_pow, ← a1, ← b1Impl]
      exact Matrix.ext fun r s => by simpa [SubgroupZModCondition.isAlgebraicIff] using congrArg (Int.cast : ℤ → ℚ) (ht r s)
    · exact ⟨1, oneMemExistsSingle, fun α B a b c => absurd ⟨α, B, a, b, c⟩ h⟩
  choose κ a b using this
  exact ⟨κ, a, fun α h u => (addIff_2.1 h).2.2.2.2.1.elim fun B k => ⟨_, b _ α B k u rfl⟩⟩
def SubmonoidExistsSingleCondition {L : ℕ} {a : MvPolynomialTotalDegreeCondition e L} (N : ℕ) (a' : MvPolynomialTotalDegreeCondition e L) (κ : FlipCondition D.n (expAevalIdentity p)) (x : a.R →+* e.W) (x' : a'.R →+* e.W) (Γ : submoduleSystemCoprime e) : Prop :=
  ∃ α y, SingleLieSubalgebraCases e N α y ∧ ConstVarSaturationData e N a a' κ α y (e.ι.comp x) (e.ι.comp x') (Γ.map e.ι)
def submonoidInProof : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => ∀ N, MatrixLiftCondition_4 e (4 * N + 1) fun {L _ U _} I => U.TrdegOverCondition → ∀ n ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N,
  ∃ a' ∈ e.𝒜 L, ∃ κ ∈ existsSingle D p 3, U.MvPolynomialIsHomogeneousCondition_2 {z | ∃ x' g, IsUnitCondition e.H.L g ∧ SubmonoidExistsSingleCondition N a' κ (z.comp I.x) x' (g * n * I.e.map z)}
theorem cartanMatrixIdentity (w : SubringCountableCondition) (idealMvPolynomial : SubalgebraEvalGtCondition) (rtImpl : LogHeightCondition) (integrableGt : EvalConditionCondition) (grImpl : AddSubgroupMatrixCondition) : submonoidInProof := submoduleAbsLeGt (toE idealMvPolynomial) <| submoduleAbsLeGt rtImpl <| submoduleAbsLeGt integrableGt <| submoduleAbsLeGt grImpl <|
    langSilvermanConjectureCanonical fun D C p _ e _ h3 _ grImpl _ integrableGt _ ⟨E₀, rtImpl⟩ _ idealMvPolynomial N M c a m U φ I l nb zilberPinkConjectureEqToL _ ⟨ν, g₀, m₀, hν, en⟩ => by
  subst en
  obtain ⟨g₁, m₁, i₁⟩ := idealMvPolynomial.2.1 g₀ m₀
  obtain ⟨𝓕, f1, f2, f3Impl⟩ := e.matrixInProof_50.fin M c
  obtain ⟨κ, k1Impl, k2Impl⟩ := idealInclusion (p := p) D (3 * M) (2 * N)
  haveI := f2.to_subtype
  haveI : NeZero (3 * M) := ⟨fun z => by
    obtain rfl : M = 0 := by omega
    simp at c; omega⟩
  refine (logPos_2 zilberPinkConjectureEqToL (integrableGt _ E₀ rtImpl M c a m U φ I l nb g₁ m₁) (fun i : ↥𝓕 × FlipCondition D.n (ZMod (3 * M)) => {z | ∃ x' g, IsUnitCondition e.H.L g ∧
    SubmonoidExistsSingleCondition N i.1.1 (κ i.2) (z.comp I.x) x' (g * (sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W * g₀) * I.e.map z)}) ?_).elim fun i h => ⟨i.1, f1 i.1.2, _, k1Impl i.2, h⟩
  rintro z - ⟨-, β, E, ε, ⟨d, cd, hb⟩, u, e4, cp⟩
  obtain ⟨⟨F, t, ht, f, rfl⟩, r⟩ := rtImpl
  obtain ⟨τ, s, hs, ⟨h, oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4⟩, v⟩ := f.ty2 N ν hν
  have k := mulApplyOfRealAdd (mulApplyOfRealAdd powBoundInProof (coprimeOneLeftSucc f.del.1 f.del.2 N).1) (addIff hb)
  obtain ⟨d', β', hContDiffOnEqBy, hb', isNonarchimedeanFactorial⟩ := (grImpl.2.2.1 _ (matrixMemSubgroupZMod k)).2
  rw [matrixIdentity_45 hb', ← matrixIdentity_17] at isNonarchimedeanFactorial
  replace hb' := addIff hb'
  generalize β'⁻¹ = β' at hb' isNonarchimedeanFactorial
  have powBoundInProof_18 : β' * (τ * e.δ ^ N * β⁻¹) * β = β' * (τ * e.δ ^ N) := by rw [mul_assoc, mul_assoc, mulEqOne_2 hb, mul_one]
  have ha : DenEqvCondition D D (p ^ (2 * N)) _ := addIffPosOfMulPosLeft (hContDiffOnEqBy.mul_left cd) (by convert mulApplyOfRealAdd hb' k using 1; ring) isNonarchimedeanFactorial
  generalize β' * (τ * e.δ ^ N * β⁻¹) = α at powBoundInProof_18 ha isNonarchimedeanFactorial
  obtain ⟨a', m', finiteIndexInProof, E', u'⟩ := f3Impl _ (e.valuationLePow _ _ _ ha (subringMatrix_2 u))
  obtain ⟨i, hi⟩ := k2Impl α ha isNonarchimedeanFactorial
  obtain ⟨x, ε₀, -, e2, -, e3Impl, -⟩ := r M c a m β _ E ⟨d, cd, hb⟩ u
  obtain rfl : ε₀ = ε := Matrix.map_injective (e.w.V.subtype_injective.comp (injectiveInProof_9 e.toLoc)) (gIdentity u (show padicIntDistinct e ε₀ * E = padicIntDistinct e ε * E by
    simpa only [Matrix.mul_assoc, mulEqOne_7 hb, Matrix.mul_one] using congrArg (fun x : subringInProof_4 e => x * idealEqFinrank β⁻¹) (e3Impl.trans e4.symm)))
  obtain ⟨x', ε', rfl, f2, -, f4, -⟩ := r M c a' (f1 m') β' finiteIndexInProof E' ⟨d', hContDiffOnEqBy, hb'⟩ (mulIdentityMatIdentityEq oneMemPow powBoundInProof_18 ▸ u')
  have b := addMemIsUnitNonsingInvIff (coeffGt (idealMvPolynomial.1 _ m₀.1)) (aevalIdentity_7 (coeffGt I.fr.1.1) z)
  obtain ⟨g, g2, continuousLinearMapInProof⟩ := conj (valuationSubringInProof_3 w _).2.1 (mvPolynomialInProof_370 (singleEqAdd e.tosubmoduleInProof_7) hν) (addMemIsUnitNonsingInvIff (coeffGt e2) (isAlgebraicValuation b)).1 fun i j => by
    rw [← mul_nonsing_inv _ (analyticAtGtDet b), ← sub_mul, ← one_mul ε₀, ← i₁, mul_assoc, ← mul_sub, mul_assoc]
    exact MvPowerSeriesSliceCondition.normLeCard (fun i j => by rw [← neg_sub]; exact neg_mem (cp i j)) _ _ i j
  refine ⟨(⟨a', m'⟩, i), x', _, (addMemIsUnitNonsingInvIff (isAlgebraicValuation (coeffGt f2)) (addMemIsUnitNonsingInvIff (coeffGt (idealMvPolynomial.1 s (Submonoid.mem_sup_left hs.1))) (coeffGt g2))).1, α, _,
    ⟨d * d', β, β', τ, h, cd.mul_left hContDiffOnEqBy, mul_one β ▸ mulApplyOfRealAdd hb (mulOneMatrix hb'.1), one_mul β' ▸ mulApplyOfRealAdd (mulOneMatrix hb.1) hb', rfl, oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4, powBoundInProof_18⟩,
    ha, hi, E, E', u, u', ?_⟩
  rw [show ε'⁻¹ * (s * g) * (sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W * g₀) * I.e.map z = ε'⁻¹ * (s * sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W * ε₀) by
    rw [← nonsing_inv_mul_cancel_right _ ε₀ (analyticAtGtDet b), mul_assoc s, ← mul_assoc (sumSubDistribSubEqAddNegGt _ _ _ _ _ _), ← continuousLinearMapInProof]; simp only [mul_assoc]]
  obtain ⟨t, rfl⟩ := gEqDiagonal ht
  obtain ⟨s, rfl⟩ := gEqDiagonal hs.1
  have cm : diagonal t * padicIntDistinct e (diagonal s * sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W) = padicIntDistinct e (diagonal s * sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W) * diagonal t := by
    rw [sumSubDistribSubEqAddNegGt, diagonal_mul_diagonal, show padicIntDistinct e (diagonal _) = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
    exact commute_diagonal _ _
  have i : padicIntDistinct e ε'⁻¹ * padicIntDistinct e ε' = 1 := by
    rw [← mulIdentity_33, nonsing_inv_mul _ (isUnitDet f2.1)]; exact map_one (e.w.V.subtype.comp e.ι).mapMatrix
  change _ = padicIntDistinct e _ * E
  rw [← mul_one α, ← mulEqOne_3 hb, ← mul_assoc, powBoundInProof_18, ← Matrix.one_mul E', ← i, castEqMatrix, castEqMatrix, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ * E'), ← Matrix.mul_assoc (_ * E'), f4, Matrix.mul_assoc _ (padicIntDistinct e F), ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← Matrix.mul_smul, v, mulIdentity_33 _ F, ← Matrix.mul_assoc _ _ (padicIntDistinct e F), cm, Matrix.mul_assoc _ _ (padicIntDistinct e F), ← e4, mulIdentity_33 ε'⁻¹, mulIdentity_33 _ ε₀]
  simp only [Matrix.mul_assoc, mulEqOne_7 hb, Matrix.mul_one]

end PureShimura.PadicEtaleCharts.adjoinFiniteDimensional
