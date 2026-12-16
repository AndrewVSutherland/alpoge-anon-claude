module

public import P.ResidueGeometry.PrimeErrorTerms.LamSubmoduleCondition
public import P.ResidueGeometry.ScaleRegimes.SubIffFamCondition
public import P.ResidueGeometry.UnipotentAveraging.SubIffFamCondition
public import P.ResidueGeometry.UnipotentAveraging.AckMembership2
public import P.ResidueGeometry.UnipotentAveraging.Iterate2
public import P.ResidueGeometry.UnipotentAveraging.MaximalIdealIdentity
public import P.ResidueGeometry.ScaleRegimes.Arithmetic

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AbsoluteValueCastCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

section CoeffCondition
variable [K : subringInProof] {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ}

theorem monotoneLift {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in subIff_2,
    s.erImpl a ≤ s.erImpl a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [antitoneStrictBound, lamBound_2] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

theorem SubIffFamCondition_3.mono {j a a' c c' : ℕ} (h : SubIffFamCondition_3 d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') :
    SubIffFamCondition_3 d n C₀ j a' c' := by
  filter_upwards [h, monotoneLift ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem SubIffFamCondition_4.mono {C₁ : ℝ} {j a c c' : ℕ} (h : SubIffFamCondition_4 d n C₀ C₁ j a c) (hc : c ≤ c') :
    SubIffFamCondition_4 d n C₀ C₁ j a c' := by
  filter_upwards [h, monotoneLift (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

def subringMvPowerSeries_2 : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * subringMvPowerSeries_2 j + 1729
omit K in
theorem addEqPow_13 (j : ℕ) : subringMvPowerSeries_2 j + 1729 = 1729 * 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [subringMvPowerSeries_2, pow_succ]; omega

variable [Bd (n : ℝ)] [Bd (C₀ : ℝ)] [Bd C]

theorem succPosLe (hA : d.NumberFieldAlgebraMapCondition C) (h₀ : 10 ≤ C₀) :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 3) ≤ K.al → subringMvPowerSeries_2 j ≤ K.be → SubIffFamCondition_3 d n C₀ j a (subringMvPowerSeries_2 j) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => filterUpwardsIsRat hA a
  | succ j ih =>
    intro hj a₅ halImpl hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a₅ + 3) = 1755 ^ j * (1755 * a₅ + 5265) := by ring
    have low : 1755 * a₅ + 5265 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ halImpl)
    rw [subringMvPowerSeries_2] at hbe ⊢
    obtain ⟨a₄, e₄, h₅⟩ := maximalIdealIdentity_2 hA h₀ hj a₅ (by omega)
    obtain ⟨a₃, e₃, h₄⟩ := castAddEqV hA h₀ hj a₄ (by omega)
    obtain ⟨a₂, e₂, h₃⟩ := aevalIdentity_8 hA h₀ hj a₃ (by omega)
    obtain ⟨a₁, e₁, h₂⟩ := starIdentity hA h₀ hj a₂ (by omega)
    have hc := ih (Nat.le_of_lt hj) a₁ ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ halImpl)) (by omega)
    obtain ⟨c₂, f₂, k₂⟩ := h₂ (subringMvPowerSeries_2 j) (by omega)
    obtain ⟨c₃, f₃, k₃⟩ := h₃ c₂ (by omega)
    obtain ⟨c₄, f₄, k₄⟩ := h₄ c₃ (by omega)
    obtain ⟨diagonalInProof_6, f₅, hCBound_3⟩ := h₅ c₄ (by omega)
    exact (hCBound_3 (k₄ (k₃ (k₂ hc)) (hc.mono (by omega) (by omega)))).mono le_rfl (by omega)

theorem monoZeroLeLe (hA : d.NumberFieldAlgebraMapCondition C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [Bd C₁] :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 12) ≤ K.al → subringMvPowerSeries_2 j + 225 ≤ K.be → SubIffFamCondition_4 d n C₀ C₁ j a (subringMvPowerSeries_2 j + 224) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => (arithmeticInProof_30 hA h₀ C₁ a).mono (Nat.zero_le _)
  | succ j ih =>
    intro hj a' halImpl hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a' + 12) = 1755 ^ j * (1755 * a' + 21060) := by ring
    have low : 1755 * a' + 21060 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ halImpl)
    have hS : subringMvPowerSeries_2 (j + 1) = 2 * subringMvPowerSeries_2 j + 1729 := rfl
    obtain ⟨a, singleIdentity, h⟩ := fgDefMapSpanGt hA h₀ C₁ hj a' (by omega)
    have h₁ := succPosLe hA h₀ (j + 1) hj a ((Nat.mul_le_mul_left _ (by omega)).trans halImpl) (by omega)
    have h₂ := ih (Nat.le_of_lt hj) a ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ halImpl)) (by omega)
    obtain ⟨c, polynomialEqMvPolynomial, hc⟩ := h (subringMvPowerSeries_2 (j + 1)) (by omega)
    exact polynomialEqMvPolynomial ▸ hc h₁ (h₂.mono (by omega))

theorem zLeValuationIdentity (hA : d.NumberFieldAlgebraMapCondition C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [Bd C₁] (halImpl : 17 * 1755 ^ n ≤ K.al)
    {c : ℕ} (hc : 1729 * 2 ^ n ≤ c) (hbe : c ≤ K.be) : ∀ᶠ s : Sc in subIff_2, ∀ j : Fin n,
    ∀ (𝒮 : FamImpl A n C₀ s) (z : ℝ), 10 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J →
      IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.erImpl 5) (s.valuationIdentity_5 * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  refine eventually_all.2 fun j => ?_
  have h₁ : 1755 ^ ((j : ℕ) + 1) ≤ 1755 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₂ : 2 ^ ((j : ℕ) + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₃ := addEqPow_13 ((j : ℕ) + 1)
  exact (monoZeroLeLe hA h₀ C₁ (j + 1) j.2 5 (by omega) (by omega)).mono (by omega)
end CoeffCondition

open Classical in
def resLog {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), ExpSymSubmoduleValuationSubringData (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd ((Real.log J)⁻¹ ^ 2) l ≤ lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        ExpSymSubmoduleValuationSubringData (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').SubmoduleZModCondition_2 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : MixedSampleSpace → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J → MeasureUniformOnCondition J z L →
        ∃ (y : A.M.F) (supportLeLog : Finset ℕ), A.IsFiniteStepGenerated y ∧ y.firstMoment = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * lo ((Real.log J)⁻¹ ^ 2) l * windowMass ((Real.log J)⁻¹ ^ 2) * z +
            Real.log J ^ C ∧
          (supportLeLog.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ supportLeLog → ∀ (E : MixedSampleSpace → ZMod ((p : ℕ) ^ n)) (I : Finset MixedAlphabetIndex), IsUniformLocal E →
            SamplePartition.IsSupportedOn (Setoid.ker E) I → SamplePartition.IsSupportedOn (Setoid.ker L) I →
            sizeInProof_3 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.reduceFiltration p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

theorem resLogGt {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {C : ℝ} (h : d.NumberFieldAlgebraMapCondition C) {n C₀ m b c : ℕ} {C₁ J : ℝ} (h₀ : 10 ≤ C₀)
    (scaledMinorValuationRatio : n ≤ m) (hMBound_15 : C₀ ≤ m) (hMBound_14 : C₁ ≤ m) (maxInProof_6 : C ≤ m) (hb : 17 * 1755 ^ n + m + 5 ≤ b)
    (hc : 1729 * 2 ^ n ≤ c)
    (hT : 10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ Real.log J) (finsuppSingle_53 : Real.log J ^ (b * c) ≤ J) :
    resLog d (fun p _ _ _ 𝒥 => LamSubmoduleCondition (p := p) 𝒥) n C₀ C₁ b
      (max (b * c) (10 * ((n + 4) * C₀ + 21))) J := by
  have two : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  let K : subringInProof := ⟨m, b - 1, c, by omega, by omega⟩
  have : Bd (n : ℝ) := ⟨Nat.cast_le.2 scaledMinorValuationRatio⟩
  have : Bd (C₀ : ℝ) := ⟨Nat.cast_le.2 hMBound_15⟩
  have : Bd C₁ := ⟨hMBound_14⟩
  have : Bd C := ⟨maxInProof_6⟩
  have all := iffSubIffSubring.1 ((zLeValuationIdentity (n := n) h h₀ C₁ (show _ ≤ b - 1 by omega) hc le_rfl).and
    ((mulLePow_2 n (C₀ := C₀) (by omega)).and (lamBound_2.and (lamBound 2 1 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))))))
  have idealLeOne : (7 : ℝ) ≤ Real.log J := (xLeSubring (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ Real.log J := by linarith
  have hJImpl : (7 : ℝ) ≤ J :=
    idealLeOne.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans finsuppSingle_53)
  have ok : ∀ l : ℝ, Real.log J ^ b / 2 ≤ l → l ≤ Real.log J ^ b → subringInProof.SubringLamCondition ⟨J, l⟩ := fun l hl hl' => by
    have hpowImpl : Real.log J ^ (b - 1) ≤ l :=
      calc Real.log J ^ (b - 1) = Real.log J ^ (b - 1) * 2 / 2 := by ring
        _ ≤ Real.log J ^ (b - 1) * Real.log J / 2 := by gcongr; linarith
        _ = Real.log J ^ b / 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ l := hl
    refine ⟨hT, hpowImpl, ?_⟩
    calc l ^ c ≤ (Real.log J ^ b) ^ c := pow_le_pow_left₀ (le_trans (by positivity) hpowImpl) hl' c
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  clear all ok hT finsuppSingle_53 idealLeOne
  intro Λ hΛ hd
  have hη : (0 : ℝ) < (Real.log J)⁻¹ ^ 2 := by positivity
  have existsCongr : (Real.log J)⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    combEqAdd_3 (p := p) (A.res p) n _ Λ hη existsCongr (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hJImpl.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.logSubIff ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log J by linarith)
    simp only [Sc.t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, supportLeLog, hUnivGtGood, hgood⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, supportLeLog, hy.fin, hy.mean, hy.range.2 _ (by simp [Sc.t]), ?_, hy.ht.trans ?_, hUnivGtGood, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [Sc.t]))
  · have h1 : (l : ℝ) ^ c ≤ Real.log J ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [Sc.valuationIdentity_5, Sc.t, Sc.subringMembership]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hDepPos_3 : DependsOn (fun ω => E ω ≠ submoduleInProof_2 _ L ω) (I : Set MixedAlphabetIndex) := fun ω ω' hω => by
      simp only [submoduleInProof_2, dependsOnIffElimInr.2 hI hω, dependsOnIffElimInr.2 hI' hω]
    have := hgood ⟨p, h₁, h₂⟩ hp E ⟨hE, (submoduleSizeUnivEq hDepPos_3).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Sc.erImpl, Sc.t]; linarith)

end Arithmetic.AbsoluteValueCastCondition
