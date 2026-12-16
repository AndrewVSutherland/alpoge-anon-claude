import P.ResidueGeometry.ResidueApproximation.NameIsRat
import P.ResidueGeometry.ResidueApproximation.CoeffConditionCondition
import P.ResidueGeometry.ResidueApproximation.ArithmeticSubIffCondition
import P.ResidueGeometry.ResidueApproximation.MaxLogCondition

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules
open Arithmetic.ScaleRegime (subringInProof sumIffAeval subringMembership erImpl valuationIdentity_5 iffSubIffSubring monotoneLift xLeSubring)

variable (num : SubringSubmoduleCondition) (zero : SubringArithmeticCondition) (succ : SubringArithmeticCondition_3) (small : SubringArithmeticCondition_2)
include num zero succ small

section CoeffCondition
variable [K : subringInProof] {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n : ℕ} [ScaleRegime.Bd (n : ℝ)] [ScaleRegime.Bd ((10 : ℕ) : ℝ)] [ScaleRegime.Bd C]
theorem filterUpwardsMonotoneLift (hA : d.NumberFieldAlgebraMapCondition C) (hn : 1 ≤ n) (halImpl : (108 * n + 72) * (n + 1) + 9 ≤ K.al) {j a c : ℕ} (hj : j ≤ n)
    (ha : a ≤ 9 * n + 5) (hc : 256 ≤ c) : ArithmeticSubIffCondition_2 d (n := n) (C₀ := 10) (fun _ 𝒮 => ∀ p, CoeffConditionCondition_2 (𝒮 p)) j a c := by
  have hAddIdentity_125 : (12 * (9 * n + 5) + 12) * (n + 1) + 9 ≤ K.al := by rwa [show 12 * (9 * n + 5) + 12 = 108 * n + 72 by ring]
  filter_upwards [iffSubIffSubring.2 fun _ h => h, monotoneLift ha hc, Arithmetic.ScaleRegime.lamBound_2] with s hs m pos 𝒮 hMem_30 V hV sz
  have e : ((s.lamIdentity : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have adm : NatAbsMinCondition n (9 * n + 5) s := ⟨hn, by omega, hAddIdentity_125, hs⟩
  have low : ∀ p, ∃ (D : PrimeDigitModel (𝒮 p).W) (L : GoodRuleTower D (subringMembership s) s.lamIdentity), ∀ j, (𝒮 p).T.G j = (L.G j).up n := fun p => by
    rw [e]; exact hMem_30 p
  choose D L link using low
  let T : ArithmeticFamLowNameData (9 * n + 5) 𝒮 := ⟨D, L, fun p => (strictMonoEqUniv (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → EqvMvPolynomialCondition d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  obtain ⟨y, hy, hl⟩ := small T hA adm j hj (all j j le_rfl hj) V hV sz
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem zLeArithmetic (hA : d.NumberFieldAlgebraMapCondition C) (hn : 1 ≤ n) (C₁ : ℝ) [ScaleRegime.Bd C₁] (halImpl : (108 * n + 72) * (n + 1) + 9 ≤ K.al)
    {c : ℕ} (hc : 530 + 224 * n ≤ c) (hbe : c ≤ K.be) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ j : Fin n,
    ∀ 𝒮 : Arithmetic.ScaleRegime.FamImpl A n 10 s, (∀ p, CoeffConditionCondition_2 (𝒮 p)) → ∀ z : ℝ, 10 * s.logSubIff n 10 ≤ z → z ≤ C₁ * s.J →
      Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (erImpl s 5) (valuationIdentity_5 s * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  have factorialBound : 108 * n + 72 ≤ K.al := by nlinarith
  have all : ∀ j ≤ n, ∀ a, a + 9 * j ≤ 9 * n + 5 →
      ArithmeticSubIffCondition d (n := n) (C₀ := 10) (fun _ 𝒮 => ∀ p, CoeffConditionCondition_2 (𝒮 p)) C₁ j a (256 + 224 * j) := fun j => by
    induction j with
    | zero =>
      exact fun _ a _ => Filter.Eventually.mono
        ((Arithmetic.ScaleRegime.arithmeticInProof_30 hA le_rfl C₁ a).mono (Nat.zero_le _)) fun s h 𝒮 _ => h 𝒮
    | succ j ih =>
      intro hj a' ha
      obtain ⟨a, singleIdentity, h⟩ := existsArithmeticSubring (𝒢 := fun _ 𝒮 => ∀ p, CoeffConditionCondition_2 (𝒮 p)) hA le_rfl C₁ hj a' (by omega)
      obtain ⟨c, polynomialEqMvPolynomial, hc⟩ := h (256 + 224 * j) (by omega)
      rw [show 256 + 224 * (j + 1) = c by omega]
      exact hc (filterUpwardsMonotoneLift num zero succ small hA hn halImpl hj (by omega) (by omega)) (ih (by omega) a (by omega))
  refine eventually_all.2 fun j => ?_
  filter_upwards [all (j + 1) j.2 5 (by omega), monotoneLift (le_refl 5) (show 256 + 224 * ((j : ℕ) + 1) ≤ c by omega)]
    with s H m 𝒮 hMem_30 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 hMem_30 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩
end CoeffCondition

theorem resLogGt {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {C : ℝ} (h : d.NumberFieldAlgebraMapCondition C) {n m b c : ℕ} {C₁ J t : ℝ} (hn : 1 ≤ n)
    (aevalEqZero : n ≤ m) (modelInProof_8 : 10 ≤ m) (hMBound_14 : C₁ ≤ m) (maxInProof_6 : C ≤ m) (hb : (108 * n + 72) * (n + 1) + m + 10 ≤ b) (hc : 530 + 224 * n ≤ c)
    (hT : 10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ t) (finsuppSingle_53 : t ^ (b * c) ≤ J) (differentiableOnEqExp : Real.log J ≤ t) :
    Arithmetic.ScaleRegime.resLog d (fun p _ _ _ 𝒥 => PrimePowerModules.LamSubmoduleCondition (p := p) 𝒥) n 10 C₁ b
      (max (b * c) (10 * ((n + 4) * 10 + 21))) J t := by
  let K : subringInProof := ⟨m, b - 1, c, t, by omega, by omega⟩
  have : ScaleRegime.Bd (n : ℝ) := ⟨Nat.cast_le.2 aevalEqZero⟩
  have : ScaleRegime.Bd ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 modelInProof_8⟩
  have : ScaleRegime.Bd C₁ := ⟨hMBound_14⟩
  have : ScaleRegime.Bd C := ⟨maxInProof_6⟩
  have all := iffSubIffSubring.1 ((zLeArithmetic num zero succ small h hn C₁ (show _ ≤ b - 1 by omega) hc le_rfl).and
    ((Arithmetic.ScaleRegime.mulLePow_2 n (C₀ := 10) (by omega)).and (Arithmetic.ScaleRegime.lamBound_2.and (Arithmetic.ScaleRegime.lamBound 2 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))))))
  have idealLeOne : (7 : ℝ) ≤ t := (xLeSubring (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have hJImpl : (7 : ℝ) ≤ J :=
    idealLeOne.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans finsuppSingle_53)
  have ok : ∀ l : ℝ, t ^ b / 2 ≤ l → l ≤ t ^ b → subringInProof.SubringLamCondition ⟨J, l⟩ := fun l hl hl' => by
    have hpowImpl : t ^ (b - 1) ≤ l :=
      calc t ^ (b - 1) = t ^ (b - 1) * 2 / 2 := by ring
        _ ≤ t ^ (b - 1) * t / 2 := by gcongr; linarith
        _ = t ^ b / 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ l := hl
    refine ⟨hT, hpowImpl, ?_, differentiableOnEqExp⟩
    calc l ^ c ≤ (t ^ b) ^ c := pow_le_pow_left₀ (le_trans (by positivity) hpowImpl) hl' c
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  clear all ok hT finsuppSingle_53 idealLeOne
  have e_t : ∀ s : Sc, sumIffAeval s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have existsCongr : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    combEqAdd_2 (p := p) (A.res p) n _ Λ hη existsCongr (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hJImpl.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' heightLeFinrank => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.logSubIff ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * 10 + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  obtain ⟨y, hy, supportLeLog, hUnivGtGood, hgood⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) (fun p => hL p.1 p.2.1 p.2.2 l) z hz₀ hz' L heightLeFinrank
  refine ⟨y, supportLeLog, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, hUnivGtGood, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 : (l : ℝ) ^ c ≤ t ^ max (b * c) (10 * ((n + 4) * 10 + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [Arithmetic.ScaleRegime.valuationIdentity_5, Arithmetic.ScaleRegime.subringMembership, e_t]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hDepPos_3 : DependsOn (fun ω => E ω ≠ submoduleInProof_2 _ L ω) (I : Set MixedAlphabetIndex) := fun ω ω' hω => by
      simp only [submoduleInProof_2, dependsOnIffElimInr.2 hI hω, dependsOnIffElimInr.2 hI' hω]
    have := hgood ⟨p, h₁, h₂⟩ hp E ⟨hE, (submoduleSizeUnivEq hDepPos_3).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Arithmetic.ScaleRegime.erImpl, e_t]; linarith)

theorem maxLeTrans_3 : MaxLogCondition_2 := by
  intro A d h n J t hn hT hJImpl differentiableOnEqExp
  have m₁ : n ≤ maxInProof_2 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ maxInProof_2 2000 n := le_max_right _ _
  have H := resLogGt num zero succ small d h (C₁ := 2) (b := maxInProof_24 n) (c := maxInProof_23 n) hn m₁ (by omega)
    (by exact_mod_cast (show 2 ≤ maxInProof_2 2000 n by omega)) (by exact_mod_cast m₂) le_rfl le_rfl hT hJImpl differentiableOnEqExp
  have e : 10 * ((n + 4) * 10 + 21) ≤ maxInProof_24 n * maxInProof_23 n :=
    le_trans (by unfold maxInProof_23; omega) (Nat.mul_le_mul_right _ (show 2 ≤ maxInProof_24 n by unfold maxInProof_24; omega))
  rwa [max_eq_left e] at H

end Arithmetic.E.DenseGeometryEstimates
