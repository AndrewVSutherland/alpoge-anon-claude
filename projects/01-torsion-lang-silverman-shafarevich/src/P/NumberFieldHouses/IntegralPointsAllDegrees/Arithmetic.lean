import P.NumberFieldHouses.IntegralPointsAllDegrees.SupportHouse

noncomputable section
namespace Arithmetic.D.NumberFieldFinrankCondition_57
open NumberField Polynomial Arithmetic.D.PhaseSurjectiveSurjectivePhaseData Arithmetic.D.PairFilterLogUpdateCommData

section Shift
variable {F : Type} [Field F] [NumberField F]
open Module

theorem cardLeFinrank_5 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← Embeddings.card F ℂ]
  exact Fintype.card_le_of_surjective InfinitePlace.mk fun w => ⟨w.embedding, w.mk_embedding⟩

theorem filterLeOne_2 (w : InfinitePlace F) (u : F) (s : Finset ℕ) :
    (s.filter fun j : ℕ => w (u + j) < 1 / 2).card ≤ 1 := by
  refine Finset.card_le_one.2 fun j₁ h₁ j₂ h₂ => ?_
  rw [Finset.mem_filter, ← w.norm_embedding_eq] at h₁ h₂
  have h : ‖((j₁ : ℝ) - j₂ : ℝ)‖ < 1 := by
    have e : (((j₁ : ℝ) - j₂ : ℝ) : ℂ) = w.embedding (u + j₁) - w.embedding (u + j₂) := by
      rw [map_add, map_add, map_natCast, map_natCast]
      push_cast
      ring
    rw [← Complex.norm_real, e]
    exact (norm_sub_le _ _).trans_lt (by linarith [h₁.2, h₂.2])
  rw [Real.norm_eq_abs] at h
  rcases abs_sub_lt_iff.1 h with ⟨h1, h2⟩
  have a1 : (j₁ : ℝ) < j₂ + 1 := by linarith
  have a2 : (j₂ : ℝ) < j₁ + 1 := by linarith
  have b1Impl : j₁ < j₂ + 1 := by exact_mod_cast a1
  have b2Impl : j₂ < j₁ + 1 := by exact_mod_cast a2
  omega

theorem logBound_8 (u : F) (q : F[X]) (hq : q ≠ 0) :
    ∃ j : ℕ, j ≤ finrank ℚ F + q.natDegree ∧ q.eval (-(j : F)) ≠ 0 ∧
      ∀ w : InfinitePlace F, 1 / 2 ≤ w (u + j) := by
  classical
  set S := Finset.range (finrank ℚ F + q.natDegree + 1) with hS
  set B₁ := (Finset.univ : Finset (InfinitePlace F)).biUnion fun w => S.filter fun j : ℕ => w (u + j) < 1 / 2
  set B₂ := S.filter fun j : ℕ => q.eval (-(j : F)) = 0
  have h₁ : B₁.card ≤ finrank ℚ F := by
    refine (Finset.card_biUnion_le_card_mul _ _ 1 fun w _ => filterLeOne_2 w u S).trans ?_
    rw [mul_one, Finset.card_univ]
    exact cardLeFinrank_5
  have h₂ : B₂.card ≤ q.natDegree := by
    refine le_trans ?_ ((Multiset.toFinset_card_le q.roots).trans (card_roots' q))
    refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : F)) (fun j hj => ?_) (fun j₁ _ j₂ _ h => ?_)
    · simp only [B₂, Finset.mem_coe, Finset.mem_filter] at hj
      simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq, IsRoot.def]
      exact hj.2
    · simpa using h
  obtain ⟨j, hjSImpl, hValuationEqBy_6⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₂) (t := S) (by
    rw [hS, Finset.card_range]
    calc (B₁ ∪ B₂).card ≤ B₁.card + B₂.card := Finset.card_union_le _ _
      _ < finrank ℚ F + q.natDegree + 1 := by omega)
  rw [Finset.mem_union, not_or] at hValuationEqBy_6
  refine ⟨j, by rw [hS, Finset.mem_range] at hjSImpl; omega, fun h0 => hValuationEqBy_6.2 (Finset.mem_filter.2 ⟨hjSImpl, h0⟩),
    fun w => ?_⟩
  by_contra hlt
  exact hValuationEqBy_6.1 (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨hjSImpl, lt_of_not_ge hlt⟩⟩)

end Shift

section Root
variable {F : Type} [Field F] [NumberField F]
open Module

theorem MvPolynomialMonicMonicWittVectorData.subringInProof_74 {a N : ℕ} {matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : MvPolynomialMonicMonicWittVectorData a N matrixSubmoduleZMod) :
    SubfieldWittVectorCondition a N (subringInProof_40 matrixSubmoduleZMod) :=
  ⟨hG.monic.map _, by rw [hG.monic.natDegree_map, hG.deg], fun i hi => by
    rw [coeff_map]
    exact (hG.hom i hi).map _⟩

theorem abcStatementLeLog_4 {cr : ℕ → ℕ → ℕ → ℕ} (hs : NumberFieldFinrankCondition_35 cr) {a N d : ℕ} (hd : finrank ℚ F = d)
    {matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : MvPolynomialMonicMonicWittVectorData a N matrixSubmoduleZMod) {L : ℝ} (hL : 0 ≤ L)
    (logMax_19 : ∀ i e, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (hDL : ∀ i e, Real.log (max 1 (house ((((derivative matrixSubmoduleZMod).coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (h01Impl : MvPolynomial.eval ![0, 1] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0)
    {t : F} (hz : MvPolynomial.eval ![1, t] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) = 0)
    (hw : ∀ w : InfinitePlace F, w t ≤ 2) : AbcStatement.ht t ≤ cr a N d * (1 + L) + Real.log 2 := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have hmapImpl : MvPolynomial.map (algebraMap (𝓞 F) F) (mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod)) =
      finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod)) := by
    rw [derivative_map]
    exact normIdentity_4 (MvPolynomial.map (algebraMap (𝓞 F) F)) hG.monic (derivative matrixSubmoduleZMod)
  have isHomogeneousInProof_97 := finrankBoundDerivative (MvPolynomialMonicMonicWittVectorData.subringInProof_74 hG)
  have hh : (mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod)).IsHomogeneous (N * (a * (N - 1))) :=
    isHomogeneousInProof_3 hinj (by rw [hmapImpl]; exact isHomogeneousInProof_97)
  set P := MvPolynomial.aeval (![1, X] : Fin 2 → (𝓞 F)[X]) (mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod)) with hPdef
  have hEvalGtElim : Polynomial.aeval t P = 0 := by rw [hPdef, mvPolynomialIdentity_96, hmapImpl]; exact hz
  have htop : P.coeff (N * (a * (N - 1))) ≠ 0 := by
    intro h0
    apply h01Impl
    rw [evalEqCoeff_10 isHomogeneousInProof_97, ← hmapImpl, MvPolynomial.coeff_map, ← coeffIdentity_108 hh, ← hPdef,
      h0, map_zero]
  have hP0 : P ≠ 0 := fun h => htop (by rw [h, coeff_zero])
  have hc0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul P t hEvalGtElim)
  rw [Algebra.smul_def] at hy
  have h1 := abcStatementLeArithmetic hc0 hy hw
  have hlc : Arithmetic.modularFormCard.varLocalHeight P.leadingCoeff ≤ cr a N d * (1 + L) := by
    rcases coeffIdentity_62 hh P.natDegree with h | ⟨e, he⟩
    · exact absurd h hc0
    · have heightLeFinrank := hs a N d F hd matrixSubmoduleZMod (derivative matrixSubmoduleZMod) L hL hG
        ((natDegree_derivative_le _).trans (by rw [hG.deg]; omega))
        (fun i => (derivativeCoeff hG i).totalDegree_le.trans
          ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))) logMax_19 hDL e
      have heImpl : P.coeff P.natDegree = (mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod)).coeff e := he
      unfold Arithmetic.modularFormCard.varLocalHeight
      rw [leadingCoeff, heImpl]
      exact heightLeFinrank
  linarith

end Root

end Arithmetic.D.NumberFieldFinrankCondition_57

namespace Arithmetic.D
open NumberField Polynomial Arithmetic.D.PhaseSurjectiveSurjectivePhaseData Arithmetic.D.PairFilterLogUpdateCommData Arithmetic.D.NumberFieldFinrankCondition_57

section MetricSpaceCountablePolynomialDep
variable {F : Type} [Field F] [NumberField F]
open Module

def arithmeticInProof_77 (a N d : ℕ) : ℕ := d + N * (a * (N - 1))

def arithmeticInProof_73 (a N d : ℕ) : ℕ := (a * N + 2) * (arithmeticInProof_77 a N d + d + 2)

def arithmeticInProof_33 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cr a N d * (1 + N + arithmeticInProof_73 a N d) + 1 + arithmeticInProof_77 a N d + arithmeticInProof_73 a N d

theorem addLeMul_16 {a N d n c j : ℕ} (hn : n ≤ a * N) (hc : 1 + n + c ≤ a * N + 2)
    (hj : j ≤ arithmeticInProof_77 a N d) {X : ℝ} (hX : 1 ≤ X) :
    (n : ℝ) + (1 + n + c) * (d * X) + n * j ≤ arithmeticInProof_73 a N d * X := by
  have key : n + (1 + n + c) * d + n * arithmeticInProof_77 a N d ≤ arithmeticInProof_73 a N d := by
    have h1 := Nat.mul_le_mul_right d hc
    have h2 := Nat.mul_le_mul_right (arithmeticInProof_77 a N d) hn
    unfold arithmeticInProof_73
    nlinarith
  have keyImpl : ((n + (1 + n + c) * d + n * arithmeticInProof_77 a N d : ℕ) : ℝ) ≤ arithmeticInProof_73 a N d := by
    exact_mod_cast key
  push_cast at keyImpl
  have hj' : (j : ℝ) ≤ arithmeticInProof_77 a N d := by exact_mod_cast hj
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : (n : ℝ) ≤ n * X := le_mul_of_one_le_right hn0Impl hX
  have e2 : (n : ℝ) * j ≤ n * arithmeticInProof_77 a N d * X :=
    (mul_le_mul_of_nonneg_left hj' hn0Impl).trans (le_mul_of_one_le_right (by positivity) hX)
  calc (n : ℝ) + (1 + n + c) * (d * X) + n * j
      ≤ (n + (1 + n + c) * d + n * arithmeticInProof_77 a N d) * X := by nlinarith
    _ ≤ arithmeticInProof_73 a N d * X := mul_le_mul_of_nonneg_right keyImpl (by linarith)

theorem abcStatementEqZero_3 : AbcStatement.ht (0 : F) = 0 := by
  simp [AbcStatement.ht]

theorem logEqZero_4 {x : F} (h : house x ≤ 1) : Real.log (max 1 (house x)) = 0 := by
  rw [max_eq_left h, Real.log_one]

theorem houseEqN (n : ℕ) : house (n : F) = n := by
  have := house_intCast (K := F) n
  push_cast at this
  rw [this, abs_of_nonneg (Nat.cast_nonneg _)]


theorem lamFinrankPos {cr : ℕ → ℕ → ℕ → ℕ} (hs : NumberFieldFinrankCondition_35 cr) : NumberFieldFinrankCondition_132 (arithmeticInProof_33 cr) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  classical
  set lamInProof_124 := supportCoeffAbcStatement G α β lam with hAlgebraMapEqEval
  have hd1Impl : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  have hProdEqProdNonneg : ∀ p : subringInProof_4 F, 0 ≤ hP p := fun p => Finset.sum_nonneg fun _ _ => abcStatementNonneg_3 _
  have hPosLogIdentity_2 : 0 ≤ supportCoeff_3 G := Finset.sum_nonneg fun _ _ => hProdEqProdNonneg _
  have hLogIdentity_31 : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have hα0 := abcStatementNonneg_3 α
  have filterInProof_54 := abcStatementNonneg_3 β
  have hLamNonneg_2 := hProdEqProdNonneg lam
  have hX1 : 1 ≤ lamInProof_124 := by simp only [hAlgebraMapEqEval, supportCoeffAbcStatement]; linarith
  have hClosedBallMembership : 0 ≤ lamInProof_124 := by linarith
  have hsum : supportCoeff_3 G + hP lam + AbcStatement.ht α + AbcStatement.ht β ≤ lamInProof_124 := by simp only [hAlgebraMapEqEval, supportCoeffAbcStatement]; linarith
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  set J := arithmeticInProof_77 a N d with hJdef
  set K0 := arithmeticInProof_73 a N d with spaceDetIdentity
  have hcmImpl : ((arithmeticInProof_33 cr a N d : ℕ) : ℝ) = cr a N d * (1 + N + K0) + 1 + J + K0 := by
    simp only [arithmeticInProof_33, hJdef, spaceDetIdentity]
    push_cast
    ring
  have hCastNonnegIdentity_3 : (0 : ℝ) ≤ cr a N d := Nat.cast_nonneg _
  have hCastNonnegIdentity_18 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have hJ0Impl : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hArithmeticIdentity_21 : (0 : ℝ) ≤ (arithmeticInProof_33 cr a N d : ℝ) * lamInProof_124 := by positivity
  have hAddEqMulNonneg_7 : (0 : ℝ) ≤ cr a N d * (1 + N + K0) := mul_nonneg hCastNonnegIdentity_3 (by positivity)
  have hArithmeticEqBy_2 : (K0 : ℝ) * lamInProof_124 ≤ (arithmeticInProof_33 cr a N d : ℝ) * lamInProof_124 := by
    refine mul_le_mul_of_nonneg_right ?_ hClosedBallMembership
    rw [hcmImpl]
    linarith only [hAddEqMulNonneg_7, hJ0Impl]
  have hArithmeticEqBy_3 : (J : ℝ) * lamInProof_124 ≤ (arithmeticInProof_33 cr a N d : ℝ) * lamInProof_124 := by
    refine mul_le_mul_of_nonneg_right ?_ hClosedBallMembership
    rw [hcmImpl]
    linarith only [hAddEqMulNonneg_7, hCastNonnegIdentity_18]
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hLogEqLogNonneg_9 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcz : ∀ e, (0 : subringInProof_4 F).coeff e = 0 := fun e => by simp
  have hMvPolynomialIdentity_41 : ∀ e, (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff e = 0 := fun e => by simp
  by_cases ht0Impl : t = 0
  · left
    rw [ht0Impl, abcStatementEqZero_3]
    exact hArithmeticIdentity_21
  have hMvPolynomialAlgebraMap := finrankBoundDerivative hD.form
  have hValueNonneg_26 := finrankBoundNeZero hD
  obtain ⟨j, hjle, hqjImpl, hwjImpl⟩ := logBound_8 t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (finrankBound G (derivative G))) (valueNeZero_80 hMvPolynomialAlgebraMap hValueNonneg_26)
  have hjJImpl : j ≤ J := hjle.trans (by
    rw [hd, hJdef, arithmeticInProof_77]
    exact Nat.add_le_add_left (natDegreeLeN_3 hMvPolynomialAlgebraMap) _)
  have hMvPolynomialDistinct_5 : MvPolynomial.eval ![-(j : F), 1] (finrankBound G (derivative G)) ≠ 0 := by
    rwa [evalEqMvPolynomial] at hqjImpl
  have hjR : (j : ℝ) ≤ J := by exact_mod_cast hjJImpl
  have hLogIdentity_164 : (j : ℝ) * Real.log 2 ≤ J * lamInProof_124 :=
    calc (j : ℝ) * Real.log 2 ≤ J * 1 := mul_le_mul hjR hLogIdentity_3 hLogEqLogNonneg_9 hJ0Impl
      _ ≤ J * lamInProof_124 := mul_le_mul_of_nonneg_left hX1 hJ0Impl
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := hwjImpl (InfinitePlace.mk φ)
    rw [h0, ← (InfinitePlace.mk φ).norm_embedding_eq, map_zero, norm_zero] at h
    norm_num at h
  have hjtImpl : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ ht0Impl]; ring
    rw [e]
    exact mul_ne_zero ht0Impl hu0
  have hAddIdentity_43 : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    rw [show t⁻¹ + (j : F) = (1 + (j : F) * t) / t by rw [eq_div_iff ht0Impl, add_mul, inv_mul_cancel₀ ht0Impl],
      inv_div]
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    have h := hwjImpl w
    rw [hAddIdentity_43, ← w.norm_embedding_eq, map_inv₀, norm_inv, w.norm_embedding_eq]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) h
      _ = 2 := by norm_num
  have hArithmeticIdentity_5 := (Arithmetic.F.finrankFinrankPos_2 F (t⁻¹ + (j : F))).2.2.1
  have hTraceIdentity_8 := (Arithmetic.F.finrankFinrankPos_2 F t).2.2.1
  have hAbcStatementEqBy_2 : AbcStatement.ht (t / (1 + (j : F) * t)) ≤ AbcStatement.ht t + j * Real.log 2 := by
    rw [hAddIdentity_43, hArithmeticIdentity_5]
    have := abcStatementBound t⁻¹ j
    rwa [hTraceIdentity_8] at this
  have hAbcStatementEqBy_3 : AbcStatement.ht t ≤ AbcStatement.ht (t / (1 + (j : F) * t)) + j * Real.log 2 := by
    rw [hAddIdentity_43, hArithmeticIdentity_5]
    have := abcStatementBound_4 (t⁻¹ + (j : F)) j
    rw [add_sub_cancel_right, hTraceIdentity_8] at this
    exact this
  obtain ⟨m₁, hm₁, hy₁, hl₁⟩ := logPos_15 (G.support.sigma fun i => (G.coeff i).support)
    (fun p => (G.coeff p.1).coeff p.2)
  obtain ⟨m₂, hm₂, hy₂, hl₂⟩ := logPos_15 lam.support (fun e => lam.coeff e)
  obtain ⟨m₃, hMulIdentity_18, hOneStrictBound_7, wrapInProof⟩ := logPos_15 (Finset.univ : Finset (Fin 2)) ![α, β]
  have hm1 : 1 ≤ m₁ * m₂ * m₃ := Nat.mul_pos (Nat.mul_pos hm₁ hm₂) hMulIdentity_18
  have isHomogeneousGt : ((m₁ * m₂ * m₃ : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set R := (algebraMap (𝓞 F) F).range with hSubmoduleConditionEqMaxSubmodule
  have hNatCastMemIdentity : ∀ n : ℕ, (n : F) ∈ R := fun n => natCast_mem R n
  have hMulIdentity_523 : ∀ (n : ℕ) (x : F), (∃ y : 𝓞 F, (y : F) = n * x) → (n : F) * x ∈ R :=
    fun n x ⟨y, hy⟩ => RingHom.mem_range.2 ⟨y, hy⟩
  have hSubringIdentity_3 : ∀ i e, ((m₁ * m₂ * m₃ : ℕ) : F) * (G.coeff i).coeff e ∈ R := by
    intro i e
    by_cases hmem : (⟨i, e⟩ : (_ : ℕ) × (Fin 2 →₀ ℕ)) ∈ G.support.sigma fun i => (G.coeff i).support
    · have h := hMulIdentity_523 m₁ _ (hy₁ _ hmem)
      rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * (G.coeff i).coeff e =
        ((m₂ * m₃ : ℕ) : F) * ((m₁ : F) * (G.coeff i).coeff e) by push_cast; ring]
      exact R.mul_mem (hNatCastMemIdentity _) h
    · have h0 : (G.coeff i).coeff e = 0 := by
        simp only [Finset.mem_sigma, Polynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_and_or,
          not_not] at hmem
        rcases hmem with h | h
        · rw [h, hcz]
        · exact h
      rw [h0, mul_zero]
      exact R.zero_mem
  have hLamEqBy_15 : ∀ e, ((m₁ * m₂ * m₃ : ℕ) : F) * lam.coeff e ∈ R := by
    intro e
    by_cases hmem : e ∈ lam.support
    · have h := hMulIdentity_523 m₂ _ (hy₂ e hmem)
      rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * lam.coeff e = ((m₁ * m₃ : ℕ) : F) * ((m₂ : F) * lam.coeff e) by
        push_cast; ring]
      exact R.mul_mem (hNatCastMemIdentity _) h
    · rw [MvPolynomial.mem_support_iff, not_not] at hmem
      rw [hmem, mul_zero]
      exact R.zero_mem
  have hIsIntegralIdentity_9 : ((m₁ * m₂ * m₃ : ℕ) : F) * α ∈ R := by
    have h := hMulIdentity_523 m₃ _ (hOneStrictBound_7 0 (Finset.mem_univ _))
    simp only [Matrix.cons_val_zero] at h
    rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * α = ((m₁ * m₂ : ℕ) : F) * ((m₃ : F) * α) by push_cast; ring]
    exact R.mul_mem (hNatCastMemIdentity _) h
  have hIsIntegralEqOfFinite : ((m₁ * m₂ * m₃ : ℕ) : F) * β ∈ R := by
    have h := hMulIdentity_523 m₃ _ (hOneStrictBound_7 1 (Finset.mem_univ _))
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * β = ((m₁ * m₂ : ℕ) : F) * ((m₃ : F) * β) by push_cast; ring]
    exact R.mul_mem (hNatCastMemIdentity _) h
  have logInProof_153 : Real.log (m₁ * m₂ * m₃ : ℕ) ≤ d * lamInProof_124 := by
    have e1 : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support),
        (finrank ℚ F : ℝ) * AbcStatement.ht ((G.coeff p.1).coeff p.2) = finrank ℚ F * supportCoeff_3 G := by
      rw [Finset.sum_sigma, supportCoeff_3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hP, Finset.mul_sum]
    have e2 : ∑ e ∈ lam.support, (finrank ℚ F : ℝ) * AbcStatement.ht (lam.coeff e) = finrank ℚ F * hP lam := by
      rw [hP, Finset.mul_sum]
    have e3Impl : ∑ i : Fin 2, (finrank ℚ F : ℝ) * AbcStatement.ht (![α, β] i) =
        finrank ℚ F * (AbcStatement.ht α + AbcStatement.ht β) := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [e1, hdR] at hl₁
    rw [e2, hdR] at hl₂
    rw [e3Impl, hdR] at wrapInProof
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hsum hd0Impl
    rw [mul_add, mul_add, mul_add] at this
    rw [mul_add] at wrapInProof
    linarith only [this, hl₁, hl₂, wrapInProof]
  have finsuppSingle_53 : ∀ x : F, AbcStatement.ht x ≤ lamInProof_124 → Real.log (max 1 (house x)) ≤ d * lamInProof_124 := by
    intro x hx
    obtain ⟨-, -, -, -, h⟩ := logPos_12 x
    rw [hdR] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx hd0Impl)
  have hCoeffMemSubring : ∀ i e, Real.log (max 1 (house ((G.coeff i).coeff e))) ≤ d * lamInProof_124 := by
    intro i e
    refine finsuppSingle_53 _ ?_
    by_cases hi : i ∈ G.support
    · by_cases he : e ∈ (G.coeff i).support
      · calc AbcStatement.ht ((G.coeff i).coeff e) ≤ hP (G.coeff i) :=
            Finset.single_le_sum (f := fun e => AbcStatement.ht ((G.coeff i).coeff e)) (fun _ _ => abcStatementNonneg_3 _) he
          _ ≤ supportCoeff_3 G := Finset.single_le_sum (f := fun i => hP (G.coeff i)) (fun _ _ => hProdEqProdNonneg _) hi
          _ ≤ lamInProof_124 := by linarith
      · rw [MvPolynomial.mem_support_iff, not_not] at he
        rw [he, abcStatementEqZero_3]
        linarith
    · rw [Polynomial.mem_support_iff, not_not] at hi
      rw [hi, hcz, abcStatementEqZero_3]
      linarith
  have hLamIdentity_10 : ∀ e, Real.log (max 1 (house (lam.coeff e))) ≤ d * lamInProof_124 := by
    intro e
    refine finsuppSingle_53 _ ?_
    by_cases he : e ∈ lam.support
    · calc AbcStatement.ht (lam.coeff e) ≤ hP lam :=
          Finset.single_le_sum (f := fun e => AbcStatement.ht (lam.coeff e)) (fun _ _ => abcStatementNonneg_3 _) he
        _ ≤ lamInProof_124 := by linarith
    · rw [MvPolynomial.mem_support_iff, not_not] at he
      rw [he, abcStatementEqZero_3]
      linarith
  have hContinuousOnEqMod : Real.log (max 1 (house α)) ≤ d * lamInProof_124 := finsuppSingle_53 α (by linarith)
  have hCStrictBound : Real.log (max 1 (house β)) ≤ d * lamInProof_124 := finsuppSingle_53 β (by linarith)
  generalize m₁ * m₂ * m₃ = m at hSubringIdentity_3 hLamEqBy_15 hIsIntegralIdentity_9 hIsIntegralEqOfFinite logInProof_153 hm1 isHomogeneousGt
  have hExpEqLogLeIffLeExp_3 : (m : ℝ) ≤ Real.exp (d * lamInProof_124) := (Real.log_le_iff_le_exp (by positivity)).1 logInProof_153
  have hBallMembership_3 : ∀ i, (G.map (subringInProof_72 (m : F) (j : F) : subringInProof_4 F →+* subringInProof_4 F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    intro i
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | hi | hi
    · have h := mvPolynomialMembership_16 (G.coeff i) m j 0 (fun e he => by
        have hw := hD.form.hom i hi.le (MvPolynomial.mem_support_iff.1 he)
        rw [finsuppEqAdd_2] at hw
        have hk : 1 ≤ e 0 + e 1 := by
          rw [hw]
          exact Nat.mul_pos (by omega) (by omega)
        obtain ⟨y, hy⟩ := RingHom.mem_range.1 (R.mul_mem (R.pow_mem (hNatCastMemIdentity m) (e 0 + e 1 - 1)) (hSubringIdentity_3 i e))
        refine ⟨y, ?_⟩
        rw [show ((y : 𝓞 F) : F) = (algebraMap (𝓞 F) F) y from rfl, hy,
          show e 0 + e 1 + 0 = (e 0 + e 1 - 1) + 1 by omega, pow_succ]
        ring)
      rwa [pow_zero, map_one, one_mul] at h
    · have h1 : G.coeff N = 1 := by
        have := hD.form.monic.coeff_natDegree
        rwa [hD.form.deg] at this
      rw [hi, h1, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero]
      exact Subring.zero_mem _
  obtain ⟨matrixSubmoduleZMod, hLe_48⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (hBallMembership_3 i))
  have hSubringIdentity_6 : subringInProof_40 matrixSubmoduleZMod = G.map (subringInProof_72 (m : F) (j : F) : subringInProof_4 F →+* subringInProof_4 F) := hLe_48
  obtain ⟨mvPolynomialInProof_1024, hLogEqLogBound⟩ := RingHom.mem_range.1 (mvPolynomialMembership_16 lam m j 2 (fun e _ => by
    obtain ⟨y, hy⟩ := RingHom.mem_range.1 (R.mul_mem (R.pow_mem (hNatCastMemIdentity m) (e 0 + e 1 + 1)) (hLamEqBy_15 e))
    refine ⟨y, ?_⟩
    rw [show ((y : 𝓞 F) : F) = (algebraMap (𝓞 F) F) y from rfl, hy,
      show e 0 + e 1 + 2 = (e 0 + e 1 + 1) + 1 by omega, pow_succ]
    ring))
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem hIsIntegralIdentity_9 (R.mul_mem (hNatCastMemIdentity j) hIsIntegralEqOfFinite))
  obtain ⟨β₁, hβ₁⟩ := RingHom.mem_range.1 hIsIntegralEqOfFinite
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have hMulIdentity_38 : ((β₁ : 𝓞 F) : F) = (m : F) * β := hβ₁
  have dataLam : DataImpl a N (subringInProof_40 matrixSubmoduleZMod) (α₁ : F) (β₁ : F) (mvPolynomialInProof_1024.map (algebraMap (𝓞 F) F)) := by
    rw [hSubringIdentity_6, hLogEqLogBound, hα₁', hMulIdentity_38]
    exact dataSubring hD isHomogeneousGt (j : F)
  have hSubMemIdeal : MvPolynomialMonicMonicWittVectorData a N matrixSubmoduleZMod := monicMvPolynomial RingOfIntegers.coe_injective (SubfieldWittVectorCondition.monicDeg_2 dataLam.form)
  have hValueNeZero_15 : finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod)) =
      subringInProof_72 (m : F) (j : F) (finrankBound G (derivative G)) := by
    rw [hSubringIdentity_6]
    exact finrankBoundEqSubring hD.form.monic _ _
  have h01Impl : MvPolynomial.eval ![0, 1] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 := by
    rw [hValueNeZero_15, mvPolynomialIdentity_58, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      mvPolynomialIdentity_21 hMvPolynomialAlgebraMap]
    exact mul_ne_zero (pow_ne_zero _ isHomogeneousGt) hMvPolynomialDistinct_5
  have hvImpl : ![(m : F) * (1 - (j : F) * (t / (1 + (j : F) * t))), (m : F) * (t / (1 + (j : F) * t))] =
      ![(m : F) / (1 + (j : F) * t) * 1, (m : F) / (1 + (j : F) * t) * t] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
  have hMvPolynomialIdentity_38 : MvPolynomial.eval ![1, t / (1 + (j : F) * t)] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) * MvPolynomial.eval ![1, t] (finrankBound G (derivative G)) := by
    rw [hValueNeZero_15, mvPolynomialIdentity_58, hvImpl, mvPolynomialIdentity_21 hMvPolynomialAlgebraMap]
  have hptImpl : (subringInProof_40 matrixSubmoduleZMod).eval₂ (MvPolynomial.eval ![1, t / (1 + (j : F) * t)])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [hSubringIdentity_6, subringEqEval hD.form (m : F) (j : F) s t hjtImpl, hst, mul_zero]
  have hCoeffIdentity_39 : ∀ i e, (((matrixSubmoduleZMod.coeff i).coeff e : 𝓞 F) : F) =
      ((G.map (subringInProof_72 (m : F) (j : F) : subringInProof_4 F →+* subringInProof_4 F)).coeff i).coeff e := by
    intro i e
    rw [← hSubringIdentity_6, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have hBaseMembership : ∀ i e, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff e : 𝓞 F) : F))) ≤ K0 * lamInProof_124 := by
    intro i e
    rw [hCoeffIdentity_39, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have h := logLeAdd_4 (hD.form.hom i hi.le) m j 0 hm1 (by positivity) (hCoeffMemSubring i)
        logInProof_153 e
      rw [pow_zero, map_one, one_mul] at h
      have hn : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact h.trans (addLeMul_16 hn (by omega) hjJImpl hX1)
    · have hle : house (((subringInProof_72 (m : F) (j : F)) (G.coeff i)).coeff e) ≤ 1 := by
        rcases hi.lt_or_eq with hi | hi
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero, hcz,
            houseEqZero]
          exact zero_le_one
        · have h1 : G.coeff N = 1 := by
            have := hD.form.monic.coeff_natDegree
            rwa [hD.form.deg] at this
          rw [← hi, h1, map_one, MvPolynomial.coeff_one]
          split_ifs
          · rw [houseEqOne]
          · rw [houseEqZero]
            exact zero_le_one
      rw [logEqZero_4 hle]
      positivity
  have hLogEqBy_24 : ∀ e, Real.log (max 1 (house ((mvPolynomialInProof_1024.coeff e : 𝓞 F) : F))) ≤ K0 * lamInProof_124 := by
    intro e
    have hce : ((mvPolynomialInProof_1024.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * subringInProof_72 (m : F) (j : F) lam).coeff e := by
      rw [← hLogEqLogBound, MvPolynomial.coeff_map]
    rw [hce]
    have h := logLeAdd_4 hD.hlam m j 2 hm1 (by positivity) hLamIdentity_10 logInProof_153 e
    have haN : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
    exact h.trans (addLeMul_16 (by omega) (by omega) hjJImpl hX1)
  have hHouseEqBy_2 : ∀ x : F, Real.log (max 1 (house x)) ≤ d * lamInProof_124 → house ((m : F) * x) ≤ Real.exp (2 * (d * lamInProof_124)) := by
    intro x hx
    calc house ((m : F) * x) ≤ house (m : F) * house x := house_mul_le _ _
      _ ≤ Real.exp (d * lamInProof_124) * Real.exp (d * lamInProof_124) := by
          rw [houseEqN]
          exact mul_le_mul hExpEqLogLeIffLeExp_3 (houseLeExp_2 hx) (house_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * (d * lamInProof_124)) := by rw [← Real.exp_add]; ring_nf
  have hOneLeSz := addLeMul_16 (a := a) (N := N) (d := d) (n := 1) (c := 0) (j := j)
    (Nat.mul_pos (by omega) (by omega)) (by omega) hjJImpl hX1
  push_cast at hOneLeSz
  have hLogEqBy_14 : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ K0 * lamInProof_124 := by
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (j + 2 * (d * lamInProof_124)) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
      calc house ((m : F) * α + (j : F) * ((m : F) * β))
          ≤ house ((m : F) * α) + house (j : F) * house ((m : F) * β) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ Real.exp (2 * (d * lamInProof_124)) + j * Real.exp (2 * (d * lamInProof_124)) := by
            rw [houseEqN]
            exact add_le_add (hHouseEqBy_2 α hContinuousOnEqMod) (mul_le_mul_of_nonneg_left (hHouseEqBy_2 β hCStrictBound) (Nat.cast_nonneg _))
        _ = (1 + j) * Real.exp (2 * (d * lamInProof_124)) := by ring
        _ ≤ Real.exp j * Real.exp (2 * (d * lamInProof_124)) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (j : ℝ)]) (Real.exp_pos _).le
        _ = Real.exp (j + 2 * (d * lamInProof_124)) := (Real.exp_add _ _).symm
    refine (logLeB_2 (by positivity) h).trans ?_
    linarith only [hOneLeSz]
  have hLogEqBy_3 : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ K0 * lamInProof_124 := by
    rw [hMulIdentity_38]
    refine (logLeB_2 (by positivity) (hHouseEqBy_2 β hCStrictBound)).trans ?_
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith only [hOneLeSz, this]
  have hAddEqMulLeMulOfNonnegRight_4 : (K0 : ℝ) * lamInProof_124 ≤ (N + K0) * lamInProof_124 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left inlInr) hClosedBallMembership
  have hDb : ∀ i e, Real.log (max 1 (house ((((derivative matrixSubmoduleZMod).coeff i).coeff e : 𝓞 F) : F))) ≤
      (N + K0) * lamInProof_124 := by
    intro i e
    rw [derivativeEqMvPolynomial, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have h1 : house (((((i : 𝓞 F) + 1) * (matrixSubmoduleZMod.coeff (i + 1)).coeff e : 𝓞 F) : F)) ≤
          Real.exp (N + K0 * lamInProof_124) := by
        have e1 : ((((i : 𝓞 F) + 1) * (matrixSubmoduleZMod.coeff (i + 1)).coeff e : 𝓞 F) : F) =
            ((i + 1 : ℕ) : F) * (((matrixSubmoduleZMod.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
          push_cast
          ring
        rw [e1]
        refine (house_mul_le _ _).trans ?_
        rw [houseEqN, Real.exp_add]
        refine mul_le_mul ?_ (houseLeExp_2 (hBaseMembership (i + 1) e)) (house_nonneg _) (Real.exp_pos _).le
        calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
          _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
      refine (logLeB_2 (by positivity) h1).trans ?_
      have : (N : ℝ) ≤ N * lamInProof_124 := le_mul_of_one_le_right inlInr hX1
      rw [add_mul]
      linarith only [this]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hSubMemIdeal.deg]; omega), hMvPolynomialIdentity_41, mul_zero]
      have h0 : house (((0 : 𝓞 F) : F)) = 0 := by
        rw [show ((0 : 𝓞 F) : F) = 0 by norm_cast, houseEqZero]
      rw [h0, max_eq_left zero_le_one, Real.log_one]
      positivity
  by_cases hz : MvPolynomial.eval ![1, t] (finrankBound G (derivative G)) = 0
  · left
    have hz' : MvPolynomial.eval ![1, t / (1 + (j : F) * t)]
        (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) = 0 := by
      rw [hMvPolynomialIdentity_38, hz, mul_zero]
    have oneLeExpExp := abcStatementLeLog_4 hs hd hSubMemIdeal (L := (N + K0) * lamInProof_124) (by positivity)
      (fun i e => (hBaseMembership i e).trans hAddEqMulLeMulOfNonnegRight_4) hDb h01Impl hz' hw'
    rw [hcmImpl]
    have h3 := mul_le_mul_of_nonneg_left hX1 hCastNonnegIdentity_3
    rw [mul_one] at h3
    have e1 : (cr a N d : ℝ) * (1 + (N + K0) * lamInProof_124) = cr a N d + cr a N d * N * lamInProof_124 + cr a N d * K0 * lamInProof_124 := by ring
    have e2 : ((cr a N d : ℝ) * (1 + N + K0) + 1 + J + K0) * lamInProof_124 =
        cr a N d * lamInProof_124 + cr a N d * N * lamInProof_124 + cr a N d * K0 * lamInProof_124 + lamInProof_124 + J * lamInProof_124 + K0 * lamInProof_124 := by ring
    have hMulEqMulNonneg_52 : (0 : ℝ) ≤ K0 * lamInProof_124 := mul_nonneg hCastNonnegIdentity_18 hClosedBallMembership
    rw [e2]
    linarith only [hAbcStatementEqBy_3, oneLeExpExp, hLogIdentity_164, h3, hLogIdentity_3, hX1, e1, hMulEqMulNonneg_52]
  · right
    refine ⟨matrixSubmoduleZMod, α₁, β₁, mvPolynomialInProof_1024, ((m : F) / (1 + (j : F) * t)) ^ a * s, t / (1 + (j : F) * t), hSubMemIdeal, dataLam,
      fun i e => (hBaseMembership i e).trans hArithmeticEqBy_2, hLogEqBy_14.trans hArithmeticEqBy_2, hLogEqBy_3.trans hArithmeticEqBy_2, fun e => (hLogEqBy_24 e).trans hArithmeticEqBy_2, h01Impl,
      ?_, hptImpl, by linarith only [hAbcStatementEqBy_3, hLogIdentity_164, hArithmeticEqBy_3], by linarith only [hAbcStatementEqBy_2, hLogIdentity_164, hArithmeticEqBy_3], hw'⟩
    rw [hMvPolynomialIdentity_38]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero isHomogeneousGt hjtImpl)) hz

end MetricSpaceCountablePolynomialDep

end Arithmetic.D
