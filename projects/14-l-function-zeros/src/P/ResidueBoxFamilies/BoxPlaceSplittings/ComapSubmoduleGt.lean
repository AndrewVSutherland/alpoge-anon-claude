module

public import P.ResidueBoxFamilies.BoxPlaceSplittings.BoxCastId

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BlocksBoxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxShearEstimates.RangeEqTopOfSurjectiveEvalAddTheory


theorem distLeMul_79 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q')
    {s s' : ℕ → ℝ → ℝ≥0} (hs : s' = s) (J : w.AtTopMeasureCondition sc q s) (J' : w.AtTopMeasureCondition sc q' s') {W : MixedSampleSpace → ZMod q'}
    (hW : IsUniformLocal W) : dist (J.toNeZeroSubmoduleZModDigitsData.toFamImpl.Y fun o => ((W o).val : ZMod q)) (J'.toNeZeroSubmoduleZModDigitsData.toFamImpl.Y W) ≤ 20 * sc.e := by
  subst hq
  subst hs
  have hX : (fun o => ((W o).val : ZMod q)) = W := funext fun o => ZMod.natCast_zmod_val (W o)
  rw [hX]
  show dist (J.Y W) (J'.Y W) ≤ 20 * sc.e
  refine J.distLeMul_12 w J' hW hW ?_
  have : (fun ω => lieLeNorm W ω ≠ lieLeNorm W ω) = fun _ => False := funext fun ω => by simp
  rw [this]
  have hτ := sc.valuePos_2
  simp [eventProbability]
  positivity

theorem sqrtLeAdd_4 (P I : ℕ) (hP : 1 ≤ P) {e t erImpl : ℝ} (he : 0 ≤ e) (ht : 0 < t) (torsionPoints_2 : 54 * e ≤ erImpl) :
    (4 * e + 22 / t) * (P + I) + Real.sqrt P * (28 * e + 4 / t) + Real.sqrt I * (22 * e + 22 / t) ≤
      (2 * P + I) * (erImpl + 30 / t) := by
  set p := Real.sqrt (P : ℝ) with hSpanIdentity
  set s := Real.sqrt (I : ℝ) with hsdef
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg I
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hp2 : p ^ 2 = P := Real.sq_sqrt hP0
  have hs2Impl : s ^ 2 = I := Real.sq_sqrt hI0
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hp1 : 1 ≤ p := by rw [hSpanIdentity]; exact Real.one_le_sqrt.mpr hP1
  have hpP : p ≤ P := by nlinarith
  have hsIImpl : s ≤ I := by
    rcases Nat.eq_zero_or_pos I with h | h
    · subst h; simp [hsdef]
    · have : (1 : ℝ) ≤ I := by exact_mod_cast h
      have : 1 ≤ s := by rw [hsdef]; exact Real.one_le_sqrt.mpr this
      nlinarith
  have hAddEqSqNonneg : 22 * s ≤ 8 * I + 34 := by nlinarith [sq_nonneg (s - 11 / 8)]
  set u := 1 / t with hu
  have hu0 : 0 < u := by positivity
  have memComplSingletonIff_2 : 22 / t = 22 * u := by rw [hu]; ring
  have h4 : 4 / t = 4 * u := by rw [hu]; ring
  have hPowBound_74 : 30 / t = 30 * u := by rw [hu]; ring
  rw [memComplSingletonIff_2, h4, hPowBound_74]
  have k1Impl : p * (28 * e + 4 * u) ≤ P * (28 * e + 4 * u) := mul_le_mul_of_nonneg_right hpP (by positivity)
  have k2Impl : s * (22 * e) ≤ I * (22 * e) := mul_le_mul_of_nonneg_right hsIImpl (by positivity)
  have k3 : (22 * s) * u ≤ (8 * I + 34) * u := mul_le_mul_of_nonneg_right hAddEqSqNonneg hu0.le
  have k4 : 34 * u ≤ 34 * P * u := by nlinarith
  have k5 : (2 * P + I) * (54 * e) ≤ (2 * P + I) * erImpl := mul_le_mul_of_nonneg_left torsionPoints_2 (by positivity)
  have k6 : 0 ≤ e * P := by positivity
  have frameInProof_6 : 0 ≤ e * I := by positivity
  nlinarith

theorem sqrtBound_32 {P I A C : ℝ} (hP : 0 ≤ P) (hI : 0 ≤ I) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    Real.sqrt (P * A ^ 2 + I * C ^ 2) ≤ Real.sqrt P * A + Real.sqrt I * C := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt hP
  have h2 := Real.sq_sqrt hI
  have h3 : 0 ≤ Real.sqrt P * A * (Real.sqrt I * C) := by positivity
  have : (Real.sqrt P * A + Real.sqrt I * C) ^ 2 =
      Real.sqrt P ^ 2 * A ^ 2 + Real.sqrt I ^ 2 * C ^ 2 + 2 * (Real.sqrt P * A * (Real.sqrt I * C)) := by ring
  rw [this, h1, h2]
  linarith

theorem mulBoundInProof_158 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (he : sc.e ≤ (sc.T ^ 1)⁻¹) : 54 * sc.e ≤ ResidueFamilyEstimates.oneInProof sc 1 := by
  have coefficientNormInProof : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le (by positivity) coefficientNormInProof
  have h4 : (2916 : ℝ) ≤ 10 ^ 4 := by norm_num
  have hPowEqPowLePowRight_2 : (10 : ℝ) ^ 4 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have logInProof_164 : (2916 : ℝ) ≤ sc.T := le_trans (le_trans h4 hPowEqPowLePowRight_2) coefficientNormInProof
  have hMulBound_26 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) logInProof_164
  unfold ResidueFamilyEstimates.oneInProof
  rw [pow_one] at he
  have hsq : (54 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.le_sqrt (by norm_num) hLtOfLtOfLeIdentity.le]
    calc (54 : ℝ) ^ 2 = 2916 := by norm_num
      _ ≤ sc.T := logInProof_164
  have h23 : Real.sqrt sc.T ≤ sc.T ^ (2 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hMulBound_26 (by norm_num)
  have hmul : sc.T ^ (-((1 / 3 : ℝ) ^ 1)) * sc.T = sc.T ^ (2 / 3 : ℝ) := by
    have := Real.rpow_add hLtOfLtOfLeIdentity (-((1 / 3 : ℝ) ^ 1)) 1
    rw [Real.rpow_one] at this
    rw [← this]; norm_num
  have hpos : 0 < sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := Real.rpow_pos_of_pos hLtOfLtOfLeIdentity _
  have h1 : 54 * sc.e ≤ 54 * sc.T⁻¹ := by linarith
  have h2 : 54 * sc.T⁻¹ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := by
    rw [← div_eq_mul_inv, div_le_iff₀ hLtOfLtOfLeIdentity, hmul]; linarith
  linarith


theorem yIdentity_10 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {y y' : FamImpl w Γ} (h : y.Y = y'.Y) : y = y' := by
  cases y; cases y'; cases h; rfl

theorem yEqZero_36 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Subsingleton Γ] {Z : MixedSampleSpace → Γ} {y : w.A.M.F}
    (hf : IsFixedByStabilizer Z y) (hm : y.firstMoment = 0) : y = 0 := by
  have hinv : IsRenamingInvariant y := fun g => hf g (funext fun _ => Subsingleton.elim _ _)
  have hN : IsPolarToInvariants y := matrixCondition_2 hm
  have h1 : conePairing y y ≤ 0 := hN y hinv
  rw [matrixEqPow] at h1
  have h2 : radius y = 0 := by nlinarith [valueNonneg y]
  exact iffDistEqZeroDistIdentity.mp h2

theorem comapSubmoduleGt_4 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Pl] [DecidableEq Pl] [Fintype rInProof_4] [IsEmpty Pl] (e : InjectiveElimCondition Pl rInProof_4 σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a Q α)] (ha : e.SignIdentityWittVectorCondition a Q) (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc)
    {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (hk : 3 ≤ k) (wi : ℤ)
    (hptImpl : ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) (t : ℝ≥0) (ht : 1 ≤ t) (R : ℕ)
    (hR : (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R)
    {st st' : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ i, st' (e (Sum.inr i)) = st (e (Sum.inr i)))
    (hMatrixIdentity_15 : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (J' : ∀ α, w.AtTopMeasureCondition sc (e.matrixInProof_10 a Q α) (st' α))
    (famZMod_32 : ∀ π, w.AtTopMeasureCondition sc (Q (e.lo π)) (st' (e.lo π))) (δ₀ : ℝ) (he : 54 * sc.e ≤ ResidueFamilyEstimates.oneInProof sc 1) :
    CondSuccCondition (comapSubmodule (e.ex a wi) (e.bijectiveBijectiveIffInjectiveAnd ha wi)
             (aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
               comapSubmodule (e.mvPolynomialDvdAeval (ν v)) (e.submoduleCondition_3 (ν v)) (FamImpl.productSubmodules fun α => (hMatrixIdentity_15 α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
        (famBox_6 e ha (fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun π => (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (Real.sqrt (Fintype.card Pl) * (δ₀ + o₁ sc + 30 / t) + Fintype.card σ * (ResidueFamilyEstimates.oneInProof sc 1 + 30 / t)) := by
  classical
  set matrixMorGt : ∀ α, FamImpl w (ZMod (Q α)) := fun α => (hMatrixIdentity_15 α).toNeZeroSubmoduleZModDigitsData.toFamImpl with hJInvIdentity
  have hPlNonneg : Fintype.card Pl = 0 := Fintype.card_eq_zero
  have hσ : Fintype.card σ = Fintype.card rInProof_4 := by
    rw [← Fintype.card_congr e]; simp [Fintype.card_sum]
  have hsh : ∀ v : ℤ, ∀ X : Box Q, e.mvPolynomialDvdAeval v X = X := by
    intro v X; funext α
    exact e.boxSurjectiveEq v X α (fun ⟨π, _⟩ => isEmptyElim π)
  have hz : (fun v => comapSubmodule (e.mvPolynomialDvdAeval (ν v)) (e.submoduleCondition_3 (ν v)) (FamImpl.productSubmodules matrixMorGt)) = fun _ => FamImpl.productSubmodules matrixMorGt := by
    funext v
    apply yIdentity_10
    funext X
    show (FamImpl.productSubmodules matrixMorGt).Y (fun o => e.mvPolynomialDvdAeval (ν v) (X o)) = (FamImpl.productSubmodules matrixMorGt).Y X
    simp only [hsh]
  rw [hz]
  intro X' hX'
  have hSqrtIdentity_26 : Real.sqrt (Fintype.card Pl) * (δ₀ + o₁ sc + 30 / t) = 0 := by simp
  rw [hSqrtIdentity_26, zero_add]
  rcases Nat.eq_zero_or_pos (Fintype.card rInProof_4) with hI | hI
  ·
    have algebraMapInProof_146 : Fintype.card σ = 0 := by rw [hσ, hI]
    have : IsEmpty σ := Fintype.card_eq_zero_iff.mp algebraMapInProof_146
    have hz1Impl := yEqZero_36 (Z := X')
      ((comapSubmodule (e.ex a wi) (e.bijectiveBijectiveIffInjectiveAnd ha wi) (aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun _ => FamImpl.productSubmodules matrixMorGt)).fix X' hX')
      ((comapSubmodule (e.ex a wi) (e.bijectiveBijectiveIffInjectiveAnd ha wi) (aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun _ => FamImpl.productSubmodules matrixMorGt)).mean X' hX')
    have hz2 := yEqZero_36 (Z := X')
      ((famBox_6 e ha (fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun π => (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl)).fix X' hX')
      ((famBox_6 e ha (fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun π => (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl)).mean X' hX')
    rw [hz1Impl, hz2, dist_self, algebraMapInProof_146]; simp
  · have hk0Impl : 0 < k := by omega
    have ht0Impl : (0 : ℝ≥0) < t := lt_of_lt_of_le zero_lt_one ht
    have normAddLe : (0 : ℝ) < t := by exact_mod_cast ht0Impl
    have hG : 0 ≤ sc.G := le_trans (by linarith [sc.tEqLeSelfPowLe]) sc.maxBound
    have hHasFDerivAtIdentity : (Fintype.card σ : ℝ) * ((t : ℝ) * sc.G + 2) ≤ R := by
      refine le_trans ?_ hR
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      nlinarith
    have hCoeffConditionFam : CoeffCondition_3 (FamImpl.productSubmodules matrixMorGt) (R / t) (Fintype.card σ * sc.e) :=
      ApproxBoxTheory.coeffConditionGtCard           hMatrixIdentity_15 (⇑(Equiv.refl (Box Q))) (FamilyOperations.uniqueApplySymmApply _) ht0Impl hHasFDerivAtIdentity
    have hpt' : GcdCondition ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
      refine ⟨?_, fun v => ?_⟩
      · exact Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -wi, by ring⟩
      · have := hptImpl v
        intro h
        apply this
        simp only at h
        linarith
    have hX : IsUniformLocal (fun o => e.ex a wi (X' o)) := comapGt (e.bijectiveBijectiveIffInjectiveAnd ha wi) X' hX'
    have h1 := addGt_10          hν hpt' hk0Impl ht0Impl (FamImpl.productSubmodules matrixMorGt) hCoeffConditionFam _ hX
    have h2 : dist ((FamImpl.productSubmodules matrixMorGt).Y fun o => e.ex a wi (X' o))
        ((famBox_6 e ha (fun α   => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun π => (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X') ≤
        20 * sc.e * Real.sqrt   (Fintype.card rInProof_4) := by
      rw [famIdentity_6 e matrixMorGt _ hX, famBoxEqFam e ha _ _ X' hX']
      have hSuppLogBound : IsUniformLocal fun o => elimBox e a Q (X' o) :=
        comapGt                 (FamilyOperations.uniqueApplySymmApply (boxMatrix e a Q)) X' hX'
      have hU : IsUniformLocal fun o => mulMembership e Q (e.ex a wi (X' o)) :=
        comapGt                 (FamilyOperations.uniqueApplySymmApply (boxInProof_13 e Q)) _ hX
      obtain ⟨hStInProof_2, hVolumeIdentity_2⟩ := iffCardSubmoduleIndep.mp hSuppLogBound
      obtain ⟨hUc, -⟩ := iffCardSubmoduleIndep.mp hU
      set frameInProof := famInProof_25 e ha (fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun π => (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl) with hLinearIndependentGt
      have hx : ∀ β, IsFixedByStabilizer (fun o => elimBox e a Q (X' o) β)
          ((famInProof_33 e matrixMorGt β).Y fun o => mulMembership e Q (e.ex a wi (X' o)) β) ∧
          ((famInProof_33 e matrixMorGt β).Y fun o => mulMembership e Q (e.ex a wi (X' o)) β).firstMoment = 0 := by
        rintro (π | i)
        · exact isEmptyElim π
        · refine ⟨((famInProof_33 e matrixMorGt (.inr i)).fix _ (hUc _)).mono fun ω ω' h => ?_, (famInProof_33 e matrixMorGt (.inr i)).mean _ (hUc _)⟩
          show mulMembership e Q (e.ex a wi (X' ω)) (.inr i) = mulMembership e Q (e.ex a wi (X' ω')) (.inr i)
          have h' : elimBox e a Q (X' ω) (.inr i) = elimBox e a Q (X' ω') (.inr i) := h
          rw [mulMembershipEqElimBox, mulMembershipEqElimBox, h']
      have hx' : ∀ β, IsFixedByStabilizer (fun o => elimBox e a Q (X' o) β) ((frameInProof β).Y fun o => elimBox e a Q (X' o) β) ∧
          ((frameInProof β).Y fun o => elimBox e a Q (X' o) β).firstMoment = 0 :=
        fun β => ⟨(frameInProof β).fix _ (hStInProof_2 β), (frameInProof β).mean _ (hStInProof_2 β)⟩
      obtain ⟨hd, -, -⟩ := ZeroFreeHalfPlane.distIdentity_26 w.A hVolumeIdentity_2 hx hx'
      have htermImpl : ∀ β, dist ((famInProof_33 e matrixMorGt β).Y fun o => mulMembership e Q (e.ex a wi (X' o)) β)
          ((frameInProof β).Y fun o => elimBox e a Q (X' o) β) ^ 2 ≤ (20 * sc.e) ^ 2 := by
        rintro (π | i)
        · exact isEmptyElim π
        · have hq : Q (e (Sum.inr i)) = e.matrixInProof_10 a Q (e (Sum.inr i)) := by
            simp [InjectiveElimCondition.matrixInProof_10]
          have hW : IsUniformLocal fun o => (elimBox e a Q (X' o) (.inr i) : ZMod (e.matrixInProof_10 a Q (e (Sum.inr i)))) := hStInProof_2 (.inr i)
          have hd1Impl := distLeMul_79 hq (hst i) (hMatrixIdentity_15 (e (Sum.inr i))) (J' (e (Sum.inr i))) hW
          have hfunImpl : (fun o => mulMembership e Q (e.ex a wi (X' o)) (.inr i)) =
              fun o => (((elimBox e a Q (X' o) (.inr i) : ZMod (e.matrixInProof_10 a Q (e (Sum.inr i))))).val :
                ZMod (Q (e (Sum.inr i)))) := funext fun o => mulMembershipEqElimBox e Q a wi (X' o) i
          have h0 := dist_nonneg (x := (famInProof_33 e matrixMorGt (.inr i)).Y fun o => mulMembership e Q (e.ex a wi (X' o)) (.inr i))
            (y := (frameInProof (.inr i)).Y fun o => elimBox e a Q (X' o) (.inr i))
          have hle : dist ((famInProof_33 e matrixMorGt (.inr i)).Y fun o => mulMembership e Q (e.ex a wi (X' o)) (.inr i))
              ((frameInProof (.inr i)).Y fun o => elimBox e a Q (X' o) (.inr i)) ≤ 20 * sc.e := by
            show dist ((hMatrixIdentity_15 (e (Sum.inr i))).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y fun o => mulMembership e Q (e.ex a wi (X' o)) (.inr i))
              ((J' (e (Sum.inr i))).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y fun o => elimBox e a Q (X' o) (.inr i)) ≤ 20 * sc.e
            rw [hfunImpl]
            exact hd1Impl
          exact pow_le_pow_left₀ h0 hle 2
      have hsum : dist ((FamImpl.productSubmodules (famInProof_33 e matrixMorGt)).Y fun o => mulMembership e Q (e.ex a wi (X' o)))
          ((FamImpl.productSubmodules frameInProof).Y fun o => elimBox e a Q (X' o)) ^ 2 ≤ Fintype.card rInProof_4 * (20 * sc.e) ^ 2 := by
        calc _ = _ := hd
          _ ≤ ∑ _β : Pl ⊕ rInProof_4, (20 * sc.e) ^ 2 := Finset.sum_le_sum fun β _ => htermImpl β
          _ = _ := by simp [Fintype.card_sum]
      have hnn : 0 ≤ 20 * sc.e * Real.sqrt (Fintype.card rInProof_4) := by
        have := sc.valuePos; positivity
      rw [← Real.sqrt_sq dist_nonneg (x := _), show 20 * sc.e * Real.sqrt (Fintype.card rInProof_4) =
        Real.sqrt (Fintype.card rInProof_4 * (20 * sc.e) ^ 2) by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by have := sc.valuePos; positivity)]; ring]
      exact Real.sqrt_le_sqrt hsum
    have hn1 : (1 : ℝ) ≤ Fintype.card rInProof_4 := by exact_mod_cast hI
    have hsn : Real.sqrt (Fintype.card rInProof_4) ≤ Fintype.card rInProof_4 := by
      have h0 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card rInProof_4))
      have h1Impl : 1 ≤ Real.sqrt (Fintype.card rInProof_4) := Real.one_le_sqrt.mpr hn1
      nlinarith
    have he0 : 0 ≤ sc.e := sc.valuePos.le
    calc dist _ _ ≤ dist ((aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun _ => FamImpl.productSubmodules matrixMorGt).Y fun o => e.ex a wi (X' o))
            ((FamImpl.productSubmodules matrixMorGt).Y fun o => e.ex a wi (X' o)) +
          dist ((FamImpl.productSubmodules matrixMorGt).Y fun o => e.ex a wi (X' o))
            ((famBox_6 e ha (fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun π => (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X') :=
          dist_triangle _ _ _
      _ ≤ (2 * (Fintype.card σ * sc.e) + 22 / t) + 20 * sc.e * Real.sqrt (Fintype.card rInProof_4) := add_le_add h1 h2
      _ ≤ Fintype.card σ * (ResidueFamilyEstimates.oneInProof sc 1 + 30 / t) := by
        rw [hσ]
        set n : ℝ := (Fintype.card rInProof_4 : ℝ)
        have k1Impl : 20 * sc.e * Real.sqrt n ≤ 20 * sc.e * n := mul_le_mul_of_nonneg_left hsn (by positivity)
        have k2Impl : n * (54 * sc.e) ≤ n * ResidueFamilyEstimates.oneInProof sc 1 := mul_le_mul_of_nonneg_left he (by positivity)
        have k3 : 22 / (t : ℝ) ≤ n * (30 / t) := by
          rw [← mul_div_assoc, div_le_div_iff_of_pos_right normAddLe]; nlinarith
        nlinarith [mul_nonneg he0 (by positivity : (0 : ℝ) ≤ n)]


end ArtinLSeries.BlocksBoxTheory
