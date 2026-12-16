import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Ideal
import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.Kappa

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField Arithmetic

def idealInProof_65 {F : Type} [Field F] [NumberField F] {N q : ℕ} (r : ℕ) (T : Finset (FinitePlace F))
    (submoduleZMod_2 : FinitePlace F → Fin q) (a : FinitePlace F → Fin N → ℕ) (g : Fin q × Fin N) :
             Ideal (𝓞 F) :=
  ∏ v ∈ T.filter (fun v => submoduleZMod_2 v = g.1), v.maximalIdeal.asIdeal ^ (a v g.2 / r)

theorem mulBoundInProof_350 {c m r : ℕ} (a : ℕ) (hc : 0 < c) (hr : r = c * (m + 1)) :
    (1 - 1 / (c : ℝ)) * a - r ≤ ((r - m : ℕ) : ℝ) * (a / r : ℕ) := by
  have hm : m + 1 ≤ r := hr ▸ Nat.le_mul_of_pos_left _ hc
  have h₁ : (a : ℝ) ≤ r * (a / r : ℕ) + r := by
    exact_mod_cast (Nat.div_add_mod a r).symm.trans_le
        (Nat.add_le_add_left (Nat.mod_lt a (by omega)).le _)
  have h₂ : (m : ℝ) * (a / r : ℕ) ≤ 1 / c * a := by
    rw [one_div_mul_eq_div, le_div_iff₀' (by exact_mod_cast hc), ← mul_assoc]
    exact_mod_cast (Nat.mul_le_mul_right _ (hr ▸ Nat.mul_le_mul_left c m.le_succ)).trans
        (Nat.mul_div_le a r)
  rw [Nat.cast_sub (by omega)]
  linarith

theorem prodLeCard {F ι : Type} [Field F] [NumberField F] (s : Finset ι) (x : ι → 𝓞 F) :
    modularFormCard.varLocalHeight (∏ i ∈ s, x i) ≤ ∑ i ∈ s, modularFormCard.varLocalHeight (x i) := by
  refine (logBound_109 _ (∏ i ∈ s, max 1 (house (x i : F)))
    (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ =>
        le_max_left _ _)
    fun φ => ?_).trans_eq (Real.log_prod fun _ _ => by positivity)
  simp only [RingOfIntegers.coe_eq_algebraMap, map_prod, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
    (norm_embedding_le_house _ φ).trans (le_max_right _ _)

theorem addBound_603 (N q d t : ℕ) (hN : 2 ≤ N) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    6 * N * (d + 2) * explicitBounds_11 N q t + 1 ≤ explicitBounds_29 N q d t ∧ 3 + 6 * N * matrixZModEqProd N q t * d ≤ explicitBounds_29 N q d t := by
  have hr : 0 < matrixZModEqProd N q t := by unfold matrixZModEqProd; positivity
  have hl : 1 ≤ kappa9 N q t := by
    show 0 < _
    unfold kappa9
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by unfold kappa8; omega))
        (by omega)
  have h4 : 2 ≤ explicitBounds_22 N q t := hN.trans (Nat.le_mul_of_pos_left N hq)
  have hgs : explicitBounds_21 N q t = kappa9 N q t * N * matrixZModEqProd N q t := rfl
  have hw : explicitBounds_21 N q t * explicitBounds_22 N q t * (8 * d * N + 8) + 4 * N + 4 ≤ explicitBounds_29 N q d t := by
    unfold explicitBounds_29; omega
  constructor
  · have hG : 2 * explicitBounds_11 N q t ≤ explicitBounds_21 N q t :=
      calc _ ≤ N * (matrixZModEqProd N q t * kappa9 N q t) := Nat.mul_le_mul hN
            (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
        _ = _ := by rw [hgs]; ring
    have : 6 * N * (d + 2) * explicitBounds_11 N q t ≤ explicitBounds_21 N q t * explicitBounds_22 N q t * (8 * d * N + 8) :=
      calc _ = 2 * explicitBounds_11 N q t * (3 * N * (d + 2)) := by ring
        _ ≤ explicitBounds_21 N q t * (2 * (8 * d * N + 8)) := Nat.mul_le_mul hG (by nlinarith)
        _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)).trans_eq (mul_assoc _ _ _).symm
    omega
  · have hA : 6 * N * matrixZModEqProd N q t * d ≤ N * matrixZModEqProd N q t * (8 * d * N) := by
      have h0 : 6 * (N * matrixZModEqProd N q t * d) ≤ (8 * N) * (N * matrixZModEqProd N q t * d) :=
          Nat.mul_le_mul_right _ (by omega)
      calc 6 * N * matrixZModEqProd N q t * d = 6 * (N * matrixZModEqProd N q t * d) := by ring
        _ ≤ (8 * N) * (N * matrixZModEqProd N q t * d) := h0
        _ = N * matrixZModEqProd N q t * (8 * d * N) := by ring
    have hB : 1 ≤ N * matrixZModEqProd N q t := Nat.mul_pos (by omega) hr
    have hln : 1 ≤ kappa9 N q t * explicitBounds_22 N q t := Nat.mul_pos hl (by omega)
    have : 3 + 6 * N * matrixZModEqProd N q t * d ≤ explicitBounds_21 N q t * explicitBounds_22 N q t * (8 * d * N + 8) := by
      calc 3 + 6 * N * matrixZModEqProd N q t * d ≤ N * matrixZModEqProd N q t * (8 * d * N) + N * matrixZModEqProd N q t * 8 := by omega
        _ = N * matrixZModEqProd N q t * (8 * d * N + 8) := by ring
        _ ≤ (kappa9 N q t * explicitBounds_22 N q t) * (N * matrixZModEqProd N q t * (8 * d * N + 8)) :=
            Nat.le_mul_of_pos_left _ hln
        _ = explicitBounds_21 N q t * explicitBounds_22 N q t * (8 * d * N + 8) := by rw [hgs]; ring
    omega

theorem replacePLift (hDv : NumberFieldFinrankCondition_58) : NumberFieldFinrankCondition_264 kappa26Impl := by
  classical
  intro N q d t u hN F _ _ hd B _hB T submoduleZMod_2 y _hy a J submoduleZMod_138 submoduleZMod_150 submoduleZMod_140 hordImpl hvalImpl submoduleZMod_139 hJImpl hcTImpl
  replace hcTImpl := PLift.up hcTImpl
  have hN1 : 1 ≤ N := by omega
  have hd1Impl : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
  have realInProof_33 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have card : Fintype.card (Fin q × Fin N) = explicitBounds_22 N q t := by simp [explicitBounds_22]
  obtain ⟨v₀⟩ := finitePlace_6 (F := F)
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact (submoduleZMod_2 v₀).elim0)
  have wittVector_115 : ∀ v : FinitePlace F, (1 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hlg : ∀ v : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := fun v =>
    Real.log_nonneg (wittVector_115 v).le
  have hNUImpl : ∀ g, (Ideal.absNorm (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g) : ℝ) =
      ∏ v ∈ T.filter (fun v => submoduleZMod_2 v = g.1), (Ideal.absNorm v.maximalIdeal.asIdeal :
          ℝ) ^ (a v g.2 / matrixZModEqProd N q t) := by
    intro g
    simp only [idealInProof_65, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  have hIdealEqBy_9 : ∀ g, (0 : ℝ) < Ideal.absNorm (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g) := by
    intro g
    rw [hNUImpl]
    exact Finset.prod_pos fun v _ => pow_pos (by linarith [wittVector_115 v]) _
  have hIdealEqBy_6 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g) := by
    intro g
    have h : 0 < Ideal.absNorm (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g) := by exact_mod_cast hIdealEqBy_9 g
    exact_mod_cast h
  have hZZero : ∀ g, idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g ≠ ⊥ := by
    intro g h
    have h1 := hIdealEqBy_9 g
    rw [h, Ideal.absNorm_bot] at h1
    simp at h1
  have hLogEqFilter : ∀ g, Real.log (Ideal.absNorm (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g)) =
      ∑ v ∈ T.filter (fun v => submoduleZMod_2 v = g.1),
      ((a v g.2 / matrixZModEqProd N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro g
    rw [hNUImpl, Real.log_prod (fun v _ => (pow_pos (by linarith [wittVector_115 v]) _).ne')]
    exact Finset.sum_congr rfl fun v _ => Real.log_pow _ _
  have hInfinitePlaceEqFinrank : ∑ g, Real.log (Ideal.absNorm (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g)) = ∑ v ∈ T,
      ((∑ i, a v i / matrixZModEqProd N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    simp_rw [hLogEqFilter, Nat.cast_sum, Finset.sum_mul]
    rw [Fintype.sum_prod_type_right, Finset.sum_comm (s := T)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_fiberwise T submoduleZMod_2 fun v =>
      ((a v i / matrixZModEqProd N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
  have hLogEqBy_25 : ∑ g, Real.log (Ideal.absNorm (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g)) ≤ 6 * (d : ℝ) * N * J :=
    hInfinitePlaceEqFinrank.trans_le (le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (Finset.sum_le_sum fun i _ => Nat.div_le_self _ _)) (hlg v)) hordImpl)
  have hLogIdentity_122 : ∀ g, Real.log (Ideal.absNorm (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g)) ≤
      6 * (d : ℝ) * N * J := fun g =>
    (Finset.single_le_sum (fun g' _ => Real.log_nonneg (hIdealEqBy_6 g')) (Finset.mem_univ g)).trans hLogEqBy_25
  have hdisc : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have hMaxHouseEqLeMaxLeft : 1 ≤ maxHouse B := le_max_left _ _
  have hHDvdM : 0 ≤ Real.log (maxHouse B) := Real.log_nonneg hMaxHouseEqLeMaxLeft
  have hH : logDiscr_3 B = 1 + Real.log |(discr F : ℝ)| + Real.log (maxHouse B) := rfl
  have expInProof_149 : 1 ≤ logDiscr_3 B := by rw [hH]; linarith
  have hS0 : 0 ≤ logDiscr_4 F d := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hCoeffInProof_8 : logDiscr_4 F d ≤ kappa3 d * logDiscr_3 B :=
    mul_le_mul_of_nonneg_left (by rw [hH]; linarith) (Nat.cast_nonneg _)
  have hJ0Impl : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hJImpl
  have cardInProof_126 : ∀ X Y : ℕ, X ≤ 2 + explicitBounds_22 N q t * d + (d + 2) * explicitBounds_21 N q t * explicitBounds_22 N q t +
      explicitBounds_21 N q t * explicitBounds_22 N q t * d + explicitBounds_22 N q t + matrixZModEqProd N q t * explicitBounds_22 N q t * d + matrixZModEqProd N q t * d →
      Y ≤ N + 1 → kappa3 d * X + Y ≤ kappa26Impl N q d t u := by
    intro X Y hX hY
    unfold kappa26Impl
    have := Nat.mul_le_mul_left (kappa3 d) hX
    omega
  have toNatInProof_17 : ∀ X Y : ℕ, kappa3 d * X + Y ≤ kappa26Impl N q d t u →
      (X : ℝ) * logDiscr_4 F d + Y * logDiscr_3 B ≤ (kappa26Impl N q d t u : ℝ) * logDiscr_3 B := by
    intro X Y h
    have h1 : ((kappa3 d * X + Y : ℕ) : ℝ) * logDiscr_3 B ≤ (kappa26Impl N q d t u : ℝ) * logDiscr_3 B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
    have h2 : (X : ℝ) * logDiscr_4 F d ≤ X * (kappa3 d * logDiscr_3 B) :=
        mul_le_mul_of_nonneg_left hCoeffInProof_8 (Nat.cast_nonneg _)
    push_cast at h1
    linarith
  have disjointInProof_22 : logDiscr_4 F d ≤ J := by
    have h := toNatInProof_17 1 0 (cardInProof_126 1 0 (by omega) (by omega))
    push_cast at h
    linarith

  have hsg : ∀ g, ∃ x ∈ idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g, x ≠ 0 ∧ ∀ w : InfinitePlace F,
      w (x : F) ≤ Real.exp (logDiscr_4 F d) * (Ideal.absNorm (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g) :
          ℝ) ^ ((1 : ℝ) / d) :=
    fun g => finrankPosDiscr d F hd (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g) (hZZero g)
  choose mvPolynomialEqDet hUBound_3 hUNeDivNeZero hHu'v using hsg
  have hIdealEqMul : ∀ g, ∃ m : Ideal (𝓞 F), Ideal.span {mvPolynomialEqDet g} = idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g * m :=
      fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g)).mpr
        (hUBound_3 g))
  choose m hm using hIdealEqMul
  have valueNeZero_140 : ∀ g, m g ≠ ⊥ := by
    intro g h
    have h1 := hm g
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at h1
    exact hUNeDivNeZero g h1
  have hMatrixBound_9 : ∀ g, 0 < Ideal.absNorm (m g) := fun g =>
    Nat.pos_of_ne_zero fun h => valueNeZero_140 g (Ideal.absNorm_eq_zero_iff.mp h)
  have hIdealIdentity_34 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (m g) := fun g => by exact_mod_cast hMatrixBound_9 g
  obtain ⟨M, hMdefImpl⟩ : ∃ M : ℤ, M = ∏ g, (Ideal.absNorm (m g) : ℤ) := ⟨_, rfl⟩
  have hByIdentity_121 : 0 < M := by
    rw [hMdefImpl]
    exact Finset.prod_pos fun g _ => by exact_mod_cast hMatrixBound_9 g
  have hIdealIdentity_25 : ∀ g, m g ∣ Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} := fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (m g)).mpr
        (by simpa using Ideal.absNorm_mem (m g)))
  have hmM : ∀ g, m g ∣ Ideal.span {(M : 𝓞 F)} := fun g =>
    (hIdealIdentity_25 g).trans (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr
      (Int.cast_dvd_cast _ _ (by rw [hMdefImpl]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ g))))
  have hnorm : ∀ g, |(Algebra.norm ℤ (mvPolynomialEqDet g) : ℝ)| =
      (Ideal.absNorm (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g) : ℝ) * Ideal.absNorm (m g) := by
    intro g
    have h1 := congrArg Ideal.absNorm (hm g)
    rw [Ideal.absNorm_span_singleton, map_mul] at h1
    have h2 : ((Algebra.norm ℤ (mvPolynomialEqDet g)).natAbs : ℝ) = |(Algebra.norm ℤ (mvPolynomialEqDet g) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← h2]
    exact_mod_cast h1
  have hLogEqBy_29 : ∀ g, modularFormCard.varLocalHeight (mvPolynomialEqDet g) ≤ logDiscr_4 F d + Real.log
      (Ideal.absNorm (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g)) / d := by
    intro g
    have hR1 : 1 ≤ Real.exp (logDiscr_4 F d) * (Ideal.absNorm (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g) :
        ℝ) ^ ((1 : ℝ) / d) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp hS0)
          (Real.one_le_rpow (hIdealEqBy_6 g) (by positivity))
    refine (logBound_109 (mvPolynomialEqDet g) _ hR1 fun φ => ?_).trans (le_of_eq ?_)
    · rw [← InfinitePlace.apply]
      exact hHu'v g (InfinitePlace.mk φ)
    · rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (hIdealEqBy_9 g) _).ne', Real.log_exp,
        Real.log_rpow (hIdealEqBy_9 g)]
      ring
  have hLogDiscrEqBy_3 : ∀ g, modularFormCard.varLocalHeight (mvPolynomialEqDet g) ≤ logDiscr_4 F d + 6 * N * J := by
    intro g
    have h1 := hLogEqBy_29 g
    have h2 : Real.log (Ideal.absNorm (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g)) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hLogIdentity_122 g]
    linarith
  have hLogDiscrEqBy_5 : ∑ g, modularFormCard.varLocalHeight (mvPolynomialEqDet g) ≤ explicitBounds_22 N q t * logDiscr_4 F d + 6 * N * J := by
    have h1 : (∑ g, Real.log (Ideal.absNorm (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g))) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hLogEqBy_25]
    calc ∑ g, modularFormCard.varLocalHeight (mvPolynomialEqDet g) ≤ ∑ g, (logDiscr_4 F d + Real.log
          (Ideal.absNorm (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g)) / d) :=
          Finset.sum_le_sum fun g _ => hLogEqBy_29 g
      _ = explicitBounds_22 N q t * logDiscr_4 F d + (∑ g, Real.log
          (Ideal.absNorm (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g))) / d := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card, Finset.sum_div,
            nsmul_eq_mul]
      _ ≤ _ := by linarith
  have logInProof_153 : ∀ g, Real.log (Ideal.absNorm (m g)) ≤ d * logDiscr_4 F d := by
    intro g
    have h1 := (finrankPosMax d F hd (mvPolynomialEqDet g)).1
    have hpos : 0 < |(Algebra.norm ℤ (mvPolynomialEqDet g) : ℝ)| := by
      rw [hnorm]
      exact mul_pos (hIdealEqBy_9 g) (by linarith [hIdealIdentity_34 g])
    have h2 : Real.log |(Algebra.norm ℤ (mvPolynomialEqDet g) : ℝ)| ≤ Arithmetic.intLogHeight (Algebra.norm ℤ (mvPolynomialEqDet g)) :=
      Real.log_le_log hpos (le_max_right _ _)
    rw [hnorm, Real.log_mul (hIdealEqBy_9 g).ne' (by linarith [hIdealIdentity_34 g])] at h2
    have h3 := mul_le_mul_of_nonneg_left (hLogEqBy_29 g) (by positivity : (0 : ℝ) ≤ d)
    have h4 : (d : ℝ) * (logDiscr_4 F d + Real.log (Ideal.absNorm (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g)) / d) =
        d * logDiscr_4 F d + Real.log (Ideal.absNorm (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g)) := by
      field_simp
    linarith
  have hMeasureLeAdd : Real.log (M : ℝ) ≤ explicitBounds_22 N q t * d * logDiscr_4 F d := by
    have e : Real.log (M : ℝ) = ∑ g, Real.log (Ideal.absNorm (m g)) := by
      rw [hMdefImpl, Int.cast_prod, Real.log_prod]
      · simp
      · intro g _
        exact_mod_cast (hMatrixBound_9 g).ne'
    rw [e]
    calc ∑ g, Real.log (Ideal.absNorm (m g)) ≤ ∑ _g : Fin q × Fin N, (d : ℝ) * logDiscr_4 F d :=
          Finset.sum_le_sum fun g _ => logInProof_153 g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]; ring
  have hM1 : (1 : ℝ) ≤ M := by
    have : (1 : ℤ) ≤ M := by omega
    exact_mod_cast this
  have hNormBound_4 : Arithmetic.intLogHeight M = Real.log M := by
    unfold Arithmetic.intLogHeight
    rw [abs_of_pos (by linarith), max_eq_right hM1]

  have hrel : ∀ (g : Fin q) (i : Fin N) (b : Fin (N - 1)), ∃ z : 𝓞 F,
      (M : 𝓞 F) ^ matrixZModEqProd N q t * ∑ j, B g i j * y b j = mvPolynomialEqDet (g, i) ^ matrixZModEqProd N q t * z := by
    intro g i b
    have presheafInProof_2 : idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a (g, i) ^ matrixZModEqProd N q t ∣ Ideal.span
        {∑ j, B g i j * y b j} := by
      unfold idealInProof_65
      rw [← Finset.prod_pow]
      simp_rw [← pow_mul]
      apply Finset.prod_dvd_of_coprime
      · intro v _ v' _ hvv
        exact (Ideal.isCoprime_of_isMaximal fun h =>
          hvv ((FinitePlace.maximalIdeal_inj v v').mp
                  (IsDedekindDomain.HeightOneSpectrum.ext h))).pow
      · intro v hvImpl
        obtain ⟨hvT, hValuationIdentity_4⟩ := Finset.mem_filter.mp hvImpl
        apply maximalIdealDvdIdeal
        have hf : submoduleZMod_2 v = g := hValuationIdentity_4
        have h1 := hvalImpl v hvT i b
        rw [hf] at h1
        have hArithmeticRothEqSum : arithmeticRoth_3 B g i (fun j => ((y b j : 𝓞 F) : F)) =
            ((∑ j, B g i j * y b j : 𝓞 F) : F) := by
          simp only [arithmeticRoth_3, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
        rw [hArithmeticRothEqSum] at h1
        have castHomIdentity : a v i / matrixZModEqProd N q t * matrixZModEqProd N q t ≤ a v i := Nat.div_mul_le_self _ _
        exact h1.trans (inv_anti₀ (pow_pos (by linarith [wittVector_115 v]) _)
            (pow_le_pow_right₀ (wittVector_115 v).le castHomIdentity))
    have hIdealEqBy_10 : m (g, i) ^ matrixZModEqProd N q t ∣ Ideal.span {(M : 𝓞 F) ^ matrixZModEqProd N q t} := by
      rw [← Ideal.span_singleton_pow]
      exact pow_dvd_pow_of_dvd (hmM (g, i)) _
    have hdivImpl : Ideal.span {mvPolynomialEqDet (g, i) ^ matrixZModEqProd N q t} ∣
        Ideal.span {(M : 𝓞 F) ^ matrixZModEqProd N q t * ∑ j, B g i j * y b j} := by
      rw [← Ideal.span_singleton_pow, hm (g, i), mul_pow, ← Ideal.span_singleton_mul_span_singleton,
        mul_comm (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a (g, i) ^ _)]
      exact mul_dvd_mul hIdealEqBy_10 presheafInProof_2
    exact Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp hdivImpl
  choose matrixInProof_43 hyyImpl using hrel
  have hW : ∀ v : FinitePlace F, ∃ f, v (((M ^ explicitBounds_21 N q t : ℤ) : 𝓞 F) : F) ≤
      v ((∏ f' ∈ Finset.univ.erase f, ∏ i, mvPolynomialEqDet (f', i) ^ explicitBounds_11 N q t : 𝓞 F) : F) := by
    intro v
    refine ⟨submoduleZMod_2 v, ?_⟩
    rw [← Finset.prod_product' (f := fun f' i => mvPolynomialEqDet (f', i) ^ explicitBounds_11 N q t)]
    generalize hs : Finset.univ.erase (submoduleZMod_2 v) ×ˢ (Finset.univ : Finset (Fin N)) = s
    have hnot : ¬ (∏ g ∈ s, idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g ^ explicitBounds_11 N q t) ≤ v.maximalIdeal.asIdeal := by
      intro hle
      obtain ⟨g, hg, hle'⟩ := (Ideal.IsPrime.prod_le v.maximalIdeal.isPrime).mp hle
      have hvImpl := vMemS v _ _ (Ideal.IsPrime.le_of_pow_le hle')
      exact (Finset.mem_erase.mp (Finset.mem_product.mp (hs ▸ hg)).1).1
          (Finset.mem_filter.mp hvImpl).2.symm
    obtain ⟨z, hzUImpl, hzPImpl⟩ := SetLike.not_le_iff_exists.mp hnot
    apply idealMemSpanSingletonLe v z _ _ hzPImpl
    have e1 : ∀ g, Ideal.span {mvPolynomialEqDet g ^ explicitBounds_11 N q t} =
        idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g ^ explicitBounds_11 N q t * m g ^ explicitBounds_11 N q t := by
      intro g
      rw [← Ideal.span_singleton_pow, hm g, mul_pow]
    have hdivImpl : Ideal.span {∏ g ∈ s, mvPolynomialEqDet g ^ explicitBounds_11 N q t} ∣
        (∏ g ∈ s, idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g ^ explicitBounds_11 N q t) * Ideal.span
            {((M ^ explicitBounds_21 N q t : ℤ) : 𝓞 F)} := by
      rw [← Ideal.prod_span_singleton]
      simp_rw [e1]
      rw [Finset.prod_mul_distrib]
      apply mul_dvd_mul_left
      calc ∏ g ∈ s, m g ^ explicitBounds_11 N q t ∣ ∏ g ∈ s,
            Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} ^ explicitBounds_21 N q t :=
            Finset.prod_dvd_prod_of_dvd _ _ fun g _ =>
              (pow_dvd_pow_of_dvd (hIdealIdentity_25 g) _).trans (pow_dvd_pow _ (mulLeMulRightSubLeLe q t hN1))
        _ ∣ ∏ g, Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} ^ explicitBounds_21 N q t :=
            Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
        _ = Ideal.span {((M ^ explicitBounds_21 N q t : ℤ) : 𝓞 F)} := by
            rw [Finset.prod_pow, Ideal.prod_span_singleton, Ideal.span_singleton_pow, hMdefImpl]
            push_cast
            rfl
    exact Ideal.dvd_iff_le.mp hdivImpl (Ideal.mul_mem_mul hzUImpl (Ideal.mem_span_singleton_self _))
  obtain ⟨A, hPolynomialIdentity_7, hSizedLogIdentity⟩ := hDv d F hd (Fin q) (fun f => ∏ i, mvPolynomialEqDet (f, i) ^ explicitBounds_11 N q t)
      (M ^ explicitBounds_21 N q t)
    (fun f => Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hUNeDivNeZero _))
        (pow_ne_zero _ hByIdentity_121.ne') hW
  have hValueNonnegIdentity_5 : ∀ g, 0 ≤ modularFormCard.varLocalHeight (mvPolynomialEqDet g) := fun g => valueNonneg_91 (mvPolynomialEqDet g)
  have hwb := addBound_603 N q d t hN hq hd1Impl
  have hLogDiscrEqBy_4 : Arithmetic.intLogHeight M ≤ (kappa26Impl N q d t u : ℝ) * logDiscr_3 B := by
    have h := toNatInProof_17 (explicitBounds_22 N q t * d) 0 (cardInProof_126 _ 0 (by omega) (by omega))
    push_cast at h
    rw [hNormBound_4]
    linarith
  have hAddEqBy_40 : ∀ g, modularFormCard.varLocalHeight (mvPolynomialEqDet g) ≤ (8 * (d : ℝ) * N + 8) * J := by
    intro g
    have h1 := hLogDiscrEqBy_3 g
    have h2 : (N : ℝ) * J ≤ d * (N * J) := le_mul_of_one_le_left
        (mul_nonneg (by positivity) hJ0Impl) hdR
    have h3 : 0 ≤ (N : ℝ) * J := mul_nonneg (by positivity) hJ0Impl
    linarith
  have hAlgOfSizeIdentity_7 : ∀ g, modularFormCard.varLocalHeight (A g) ≤ explicitBounds_29 N q d t * J := by
    intro g
    have h1 := hSizedLogIdentity g
    have hV : ∑ f, modularFormCard.varLocalHeight (∏ i, mvPolynomialEqDet (f, i) ^ explicitBounds_11 N q t) ≤
        explicitBounds_21 N q t * (explicitBounds_22 N q t * logDiscr_4 F d) + explicitBounds_11 N q t * (6 * N * J) :=
      calc _ ≤ ∑ f, ∑ i, (explicitBounds_11 N q t : ℝ) * modularFormCard.varLocalHeight (mvPolynomialEqDet (f, i)) := Finset.sum_le_sum fun f _ =>
            (prodLeCard _ _).trans (Finset.sum_le_sum fun i _ => powLeMul_10 _ _)
        _ = explicitBounds_11 N q t * ∑ g', modularFormCard.varLocalHeight (mvPolynomialEqDet g') := by rw [Finset.mul_sum, Fintype.sum_prod_type]
        _ ≤ explicitBounds_11 N q t * (explicitBounds_22 N q t * logDiscr_4 F d) + explicitBounds_11 N q t * (6 * N * J) :=
            (mul_le_mul_of_nonneg_left hLogDiscrEqBy_5 (Nat.cast_nonneg _)).trans_eq (mul_add _ _ _)
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (mulLeMulRightSubLeLe q t hN1))
            (by positivity)) le_rfl
    have hLogLePow_13 := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ).2 (show q ≤ explicitBounds_22 N q t from Nat.le_mul_of_pos_right q hN1)) hS0
    have hx : Arithmetic.intLogHeight (M ^ explicitBounds_21 N q t) ≤ explicitBounds_21 N q t * (explicitBounds_22 N q t * d * logDiscr_4 F d) := by
      have realInProof_76 : (1 : ℝ) ≤ ((M ^ explicitBounds_21 N q t : ℤ) : ℝ) := by push_cast; exact one_le_pow₀ hM1
      unfold Arithmetic.intLogHeight
      rw [abs_of_pos (by linarith), max_eq_right realInProof_76]
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left hMeasureLeAdd (Nat.cast_nonneg _)
    simp only [Fintype.card_fin] at h1
    have h3 := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ (d : ℝ) + 2)
    have h4 := toNatInProof_17 ((d + 2) * explicitBounds_21 N q t * explicitBounds_22 N q t + explicitBounds_21 N q t * explicitBounds_22 N q t * d + explicitBounds_22 N q
        t + 1) 0
      (cardInProof_126 _ 0 (by omega) (by omega))
    push_cast at h4
    have h5 : ((6 * N * (d + 2) * explicitBounds_11 N q t + 1 : ℕ) : ℝ) * J ≤ explicitBounds_29 N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.1) hJ0Impl
    push_cast at h5
    linarith
  have hMatrixEqBy_15 : ∀ g i b, modularFormCard.varLocalHeight (matrixInProof_43 g i b) ≤ explicitBounds_29 N q d t * J := by
    intro g i b
    have hhy : ∀ b' j, house ((y b' j : 𝓞 F) : F) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
        fun b' j =>
      (le_max_right _ _).trans ((Real.log_le_iff_le_exp
          (lt_of_lt_of_le one_pos (le_max_left _ _))).mp (submoduleZMod_139 b' j))
    have hCardEqBy_2 : ∀ j, house ((B g i j : 𝓞 F) : F) ≤ maxHouse B := fun j => by
      unfold maxHouse
      refine le_max_of_le_right ?_
      refine le_ciSup_of_le (Set.finite_range fun f' : Fin q => ⨆ i' : Fin N, ⨆ j' : Fin N,
        house ((B f' i' j' : 𝓞 F) : F)).bddAbove g ?_
      refine le_ciSup_of_le (Set.finite_range fun i' : Fin N => ⨆ j' : Fin N,
        house ((B g i' j' : 𝓞 F) : F)).bddAbove i ?_
      exact le_ciSup (Set.finite_range fun j' : Fin N => house ((B g i j' : 𝓞 F) : F)).bddAbove j
    have hLogEqMulNonneg_2 : house (((∑ j, B g i j * y b j : 𝓞 F)) : F) ≤
        N * (maxHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) := by
      simp only [map_sum, map_mul]
      refine (house_sum_le_sum_house _ _).trans ?_
      calc ∑ j, house (algebraMap (𝓞 F) F (B g i j) * algebraMap (𝓞 F) F (y b j)) ≤
            ∑ _j : Fin N, maxHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
            Finset.sum_le_sum fun j _ => (house_mul_le _ _).trans
              (mul_le_mul (hCardEqBy_2 j) (hhy b j) (house_nonneg _) (by linarith))
        _ = _ := by simp
    set c0 := Real.exp (-(((d : ℝ) - 1) * modularFormCard.varLocalHeight (mvPolynomialEqDet (g, i)))) with hc0
    have hExpPosIdentity_3 : 0 < c0 := Real.exp_pos _
    have hNsubH := (finrankPosMax d F hd (mvPolynomialEqDet (g, i))).2 (hUNeDivNeZero (g, i))
    set Q := (M : ℝ) ^ matrixZModEqProd N q t * (N * (maxHouse B * Real.exp
        ((1 + 1 / (8 * (N : ℝ))) * J))) with hQ
    set E := Real.exp (matrixZModEqProd N q t * (((d : ℝ) - 1) * modularFormCard.varLocalHeight (mvPolynomialEqDet (g, i)))) with hE
    have hMulLeJ : c0 ^ matrixZModEqProd N q t * E = 1 := by
      rw [hc0, hE, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
      ring
    have hQ1Impl : 1 ≤ Q := by
      rw [hQ]
      have e1 : (1 : ℝ) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := Real.one_le_exp (by positivity)
      have e2 : (1 : ℝ) ≤ maxHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
          one_le_mul_of_one_le_of_one_le hMaxHouseEqLeMaxLeft e1
      have e3Impl : (1 : ℝ) ≤ N * (maxHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
        one_le_mul_of_one_le_of_one_le (by linarith) e2
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) e3Impl
    have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by linarith) (hValueNonnegIdentity_5 (g, i))))
    have hGenIdentity : ∀ φ : F →+* ℂ, ‖φ ((matrixInProof_43 g i b : 𝓞 F) : F)‖ ≤ Q * E := by
      intro φ
      have hw : c0 ≤ ‖φ ((mvPolynomialEqDet (g, i) : 𝓞 F) : F)‖ := by
        have h := hNsubH (InfinitePlace.mk φ)
        rw [InfinitePlace.apply] at h
        have hpos : 0 < ‖φ ((mvPolynomialEqDet (g, i) : 𝓞 F) : F)‖ :=
          norm_pos_iff.mpr ((map_ne_zero φ).mpr
              ((RingOfIntegers.coe_ne_zero_iff).mpr (hUNeDivNeZero (g, i))))
        calc c0 ≤ Real.exp (Real.log ‖φ ((mvPolynomialEqDet (g, i) : 𝓞 F) : F)‖) := Real.exp_le_exp.mpr h
          _ = _ := Real.exp_log hpos
      have hCoeffIdentity_10 : ((M : ℤ) : F) ^ matrixZModEqProd N q t * ((∑ j, B g i j * y b j : 𝓞 F) : F) =
          ((mvPolynomialEqDet (g, i) : 𝓞 F) : F) ^ matrixZModEqProd N q t * ((matrixInProof_43 g i b : 𝓞 F) : F) := by
        have := congrArg (algebraMap (𝓞 F) F) (hyyImpl g i b)
        simpa only [map_mul, map_pow, map_intCast] using this
      have hn := congrArg (fun z : F => ‖φ z‖) hCoeffIdentity_10
      simp only [map_mul, map_pow, map_intCast, norm_mul, norm_pow, Complex.norm_intCast] at hn
      have hL := norm_embedding_le_house (((∑ j, B g i j * y b j : 𝓞 F)) : F) φ
      have hce : c0 ^ matrixZModEqProd N q t ≤ ‖φ ((mvPolynomialEqDet (g, i) : 𝓞 F) : F)‖ ^ matrixZModEqProd N q t :=
        pow_le_pow_left₀ hExpPosIdentity_3.le hw _
      have hAbsOfPosIdentity : |(M : ℝ)| = M := abs_of_pos (by linarith)
      rw [hAbsOfPosIdentity] at hn
      have hynImpl := norm_nonneg (φ ((matrixInProof_43 g i b : 𝓞 F) : F))
      have hQ' : ‖φ ((matrixInProof_43 g i b : 𝓞 F) : F)‖ * c0 ^ matrixZModEqProd N q t ≤ Q := by
        rw [hQ]
        calc ‖φ ((matrixInProof_43 g i b : 𝓞 F) : F)‖ * c0 ^ matrixZModEqProd N q t ≤
              ‖φ ((matrixInProof_43 g i b : 𝓞 F) : F)‖ * ‖φ ((mvPolynomialEqDet (g, i) : 𝓞 F) : F)‖ ^ matrixZModEqProd N q t :=
              mul_le_mul_of_nonneg_left hce hynImpl
          _ = (M : ℝ) ^ matrixZModEqProd N q t * ‖φ (((∑ j, B g i j * y b j : 𝓞 F)) : F)‖ := by rw [hn]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hL.trans hLogEqMulNonneg_2) (pow_nonneg (by linarith) _)
      calc ‖φ ((matrixInProof_43 g i b : 𝓞 F) : F)‖ = ‖φ ((matrixInProof_43 g i b : 𝓞 F) : F)‖ * (c0 ^ matrixZModEqProd N q t * E) := by
            rw [hMulLeJ, mul_one]
        _ = (‖φ ((matrixInProof_43 g i b : 𝓞 F) : F)‖ * c0 ^ matrixZModEqProd N q t) * E := by ring
        _ ≤ Q * E := mul_le_mul_of_nonneg_right hQ' (by linarith)
    have differentiableOnEqExp := logBound_109 (matrixInProof_43 g i b) (Q * E)
        (one_le_mul_of_one_le_of_one_le hQ1Impl hE1) hGenIdentity
    have hLogIdentity_98 : Real.log (Q * E) = matrixZModEqProd N q t * Real.log M + (Real.log N + (Real.log (maxHouse B) +
        (1 + 1 / (8 * (N : ℝ))) * J)) + matrixZModEqProd N q t * (((d : ℝ) - 1) * modularFormCard.varLocalHeight (mvPolynomialEqDet (g, i))) := by
      have hMr : (0 : ℝ) < (M : ℝ) ^ matrixZModEqProd N q t := pow_pos (by linarith) _
      have hBe : (0 : ℝ) < maxHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
          mul_pos (by linarith) (Real.exp_pos _)
      have hMaxHouseEqMulPos : (0 : ℝ) < N * (maxHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
          mul_pos (by linarith) hBe
      rw [hQ, hE, Real.log_mul (mul_pos hMr hMaxHouseEqMulPos).ne' (Real.exp_pos _).ne',
          Real.log_mul hMr.ne' hMaxHouseEqMulPos.ne',
        Real.log_pow, Real.log_mul (ne_of_gt (by linarith)) hBe.ne',
            Real.log_mul (ne_of_gt (by linarith)) (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]
    rw [hLogIdentity_98] at differentiableOnEqExp
    have k1Impl : (matrixZModEqProd N q t : ℝ) * Real.log M ≤ matrixZModEqProd N q t * (explicitBounds_22 N q t * d * logDiscr_4 F d) :=
      mul_le_mul_of_nonneg_left hMeasureLeAdd (Nat.cast_nonneg _)
    have k2Impl : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have k3 : Real.log (maxHouse B) ≤ logDiscr_3 B := by rw [hH]; linarith
    have k4 : (1 / (8 * (N : ℝ))) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hMulLeMulOfNonnegRightIdentity_10 := mul_le_mul_of_nonneg_right k4 hJ0Impl
    have k5 : (1 + 1 / (8 * (N : ℝ))) * J ≤ 2 * J := by linarith
    have k6 : ((d : ℝ) - 1) * modularFormCard.varLocalHeight (mvPolynomialEqDet (g, i)) ≤ d * (logDiscr_4 F d + 6 * N * J) :=
      mul_le_mul (by linarith) (hLogDiscrEqBy_3 (g, i)) (hValueNonnegIdentity_5 (g, i)) (by positivity)
    have frameInProof_6 := mul_le_mul_of_nonneg_left k6 (Nat.cast_nonneg (matrixZModEqProd N q t))
    have frameInProof_7 : (N : ℝ) ≤ N * logDiscr_3 B := le_mul_of_one_le_right (by positivity) expInProof_149
    have h4 := toNatInProof_17 (matrixZModEqProd N q t * explicitBounds_22 N q t * d + matrixZModEqProd N q t * d) (N + 1)
        (cardInProof_126 _ _ (by omega) (by omega))
    push_cast at h4
    have h5 : ((3 + 6 * N * matrixZModEqProd N q t * d : ℕ) : ℝ) * J ≤ explicitBounds_29 N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.2) hJ0Impl
    push_cast at h5
    linarith

  have hSphereMembership : (kappa9 N q t : ℝ) * logIdeal_3 T a - kappa9 N q t * d * J / (4 * ((t : ℝ) + 1)) -
      6 * d * N * kappa8 N q * J ≤ ∑ g, (explicitBounds_11 N q t : ℝ) * Real.log |(Algebra.norm ℤ (mvPolynomialEqDet g) : ℝ)| := by
    have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hl : (0 : ℝ) ≤ kappa9 N q t := Nat.cast_nonneg _
    have hT : Real.log (idealAbsNorm T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Real.log_prod fun v _ => (one_pos.trans (wittVector_115 v)).ne'
    have h1 : (1 - 1 / (48 * N * (t + 1))) * logIdeal_7 T a - N * matrixZModEqProd N q t * Real.log (idealAbsNorm T) ≤
        ((matrixZModEqProd N q t - explicitBounds_10 N q t : ℕ) : ℝ) * ∑ g,
            Real.log (Ideal.absNorm (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g)) := by
      rw [hInfinitePlaceEqFinrank, hT, logIdeal_7, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← sub_mul, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum,
          Finset.mul_sum]
      refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ =>
        mulBoundInProof_350 (c := 48 * N * (t + 1)) (a v i) (by positivity)
            (by unfold matrixZModEqProd; ring))) (hlg v)
      simp [Finset.sum_sub_distrib]
    have h2 : logIdeal_3 T a ≤ logIdeal_7 T a := Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) (hlg v)
    have h3 : 1 / (48 * N * (t + 1)) * logIdeal_7 T a ≤ d * J / (8 * (t + 1)) :=
      (mul_le_mul_of_nonneg_left hordImpl (by positivity)).trans_eq (by field_simp; ring)
    have h4 : N * matrixZModEqProd N q t * Real.log (idealAbsNorm T) ≤ d * J / (8 * (t + 1)) := by
      have h := hcTImpl.down
      simp only [explicitBounds_41, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h
      rw [le_div_iff₀ (by positivity)]
      linarith only [h, le_mul_of_one_le_left hJ0Impl hdR]
    have h5 : ∑ g, Real.log (Ideal.absNorm (idealInProof_65 (matrixZModEqProd N q t) T submoduleZMod_2 a g)) ≤
        ∑ g, Real.log |(Algebra.norm ℤ (mvPolynomialEqDet g) : ℝ)| := Finset.sum_le_sum fun g _ => by
      rw [hnorm]
      exact Real.log_le_log (hIdealEqBy_9 g) (le_mul_of_one_le_right (hIdealEqBy_9 g).le (hIdealIdentity_34 g))
    calc _ ≤ kappa9 N q t * (logIdeal_3 T a - 2 * (d * J / (8 * (t + 1)))) :=
          (sub_le_self _ (by positivity)).trans_eq (by field_simp; ring)
      _ ≤ kappa9 N q t * (((matrixZModEqProd N q t - explicitBounds_10 N q t : ℕ) : ℝ) * ∑ g,
          Real.log |(Algebra.norm ℤ (mvPolynomialEqDet g) : ℝ)|) :=
          mul_le_mul_of_nonneg_left (le_trans (by linarith only [h2, h3, h4])
            (h1.trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)))) hl
      _ = _ := by rw [← Finset.mul_sum, explicitBounds_11, Nat.cast_mul]; ring
  refine ⟨mvPolynomialEqDet, fun x => matrixInProof_43 x.1 x.2.1 x.2.2, A, M, ?_⟩
  exact
    { hMNeZero := hByIdentity_121.ne'
      hOBound_2 := hLogDiscrEqBy_4
      valueNeZero_17 := hUNeDivNeZero
      hSumEqPow := fun g i b => hyyImpl g i b
      hUnivEqPow := by
        have h := hPolynomialIdentity_7
        push_cast at h
        exact h
      hAddBound_7 := hAddEqBy_40
      hMulBound_6 := fun x => hMatrixEqBy_15 x.1 x.2.1 x.2.2
      hMulBound_10 := hAlgOfSizeIdentity_7
      mvPolynomialInProof_4 := hSphereMembership }

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
