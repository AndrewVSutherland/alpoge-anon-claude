module
public import P.GaloisPrimeEstimates.TelescopingSums.IsGaloisExp
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ScaleParameters.CardBoundLeRfl

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem addIdentity_54 {g : TendstoFinsetSumCondition} {Lp : ℕ} (t : TowerConstantsImpl g Lp) (σ : L ≃ₐ[ℚ] L) {n iA tA : ℕ}
    (hK : g.K ≤ 2 * Lp) (isIntegralInProof_182 : Lp ≤ iA) (hitImpl : iA ≤ tA) (htKImpl : tA ≤ g.K)
    (honeImpl : ∀ i, iA ≤ i → i < tA → t.finiteTypeEqSpec i = 1) (hzeroImpl : ∀ i, tA ≤ i → t.finiteTypeEqSpec i = 0)
    (hn : t.n ≤ n) (h1 : 1 ≤ n) :
    ∃ C : MvPolynomialReflMoveIntegerCases g n (t.n + 1) 1 σ (Real.exp ((Lp : ℝ) * g.η)),
      ∀ τ', (C.S (t.n + 1) τ').f = (leRfl_2 σ (g.leRfl iA tA) (t.cardBoundLeRfl iA) τ').f := by
  classical
  have hft : ∀ i, t.finiteTypeEqSpec i ≤ t.n := fun i => t.anti (Nat.zero_le i)
  have hex : ∀ r : ℕ, ∃ i, t.finiteTypeEqSpec i ≤ r := fun r => ⟨g.K, by rw [t.zero g.K le_rfl]; exact Nat.zero_le r⟩
  choose h hspec hminImpl using fun r => (⟨Nat.find (hex r), Nat.find_spec (hex r),
    fun j hj => Nat.find_min (hex r) hj⟩ : ∃ m, t.finiteTypeEqSpec m ≤ r ∧ ∀ j < m, ¬ t.finiteTypeEqSpec j ≤ r)
  have hlt : ∀ r i, r < t.finiteTypeEqSpec i ↔ i < h r := by
    intro r i
    constructor
    · intro hi
      by_contra hc
      have h2 := t.anti (not_lt.mp hc)
      have h3 := hspec r
      omega
    · intro hi
      have := hminImpl r i hi
      omega
  have primeFactorsInProof_7 : ∀ r, (if r < t.n then min (h r) iA - (h r - Lp) else tA - iA) ≤ Lp := by
    intro r
    split_ifs <;> first | omega | simp_all
  refine ⟨⟨fun r τ' => ⟨fun _ => 1,
      fun i => (if τ' = 1 then (if t.n < r then (if iA ≤ i ∧ i < tA then 1 else 0) else 0) else 0) +
        (if τ' = σ then (if i < iA then min (t.finiteTypeEqSpec i) r - min (t.finiteTypeEqSpec (i + Lp)) r else 0) else 0),
      fun _ => le_rfl, fun _ _ => rfl⟩,
    fun r => if r < t.n then h r - Lp else iA,
    fun r => if r < t.n then min (h r) iA - (h r - Lp) else tA - iA,
    fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r τ' i
    have a1 := hft i
    dsimp only
    split_ifs <;> first | omega | simp_all
  · intro τ' i
    dsimp only
    split_ifs <;> first | omega | simp_all
  · intro r _
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ g.hValuePos_2.le
    exact_mod_cast primeFactorsInProof_7 r
  · intro r hr i
    have a1 := hft i
    have a2 := hft (i + Lp)
    have a3 := t.anti (Nat.le_add_right i Lp)
    rcases Nat.lt_or_ge r t.n with hrn | hrn
    · have hlab : quantitativeInProof_8 (t.n + 1) 1 σ r = σ := by
        rw [quantitativeInProof_8, if_neg (by omega)]
      rw [hlab]
      have e1 := hlt r i
      have e2 := hlt r (i + Lp)
      dsimp only
      by_cases a : i < h r <;> by_cases b : i + Lp < h r <;>
        simp only [a, b, iff_true, iff_false, not_lt] at e1 e2 <;> split_ifs <;> first | omega | simp_all
    · have hrN : r = t.n := by omega
      subst hrN
      have hlab : quantitativeInProof_8 (t.n + 1) 1 σ t.n = 1 := by
        rw [quantitativeInProof_8, if_pos rfl]
      rw [hlab]
      dsimp only
      split_ifs <;> first | omega | simp_all
  · intro r hr τ' hτ
    funext i
    have a1 := hft i
    have a2 := hft (i + Lp)
    rcases Nat.lt_or_ge r t.n with hrn | hrn
    · have hlab : quantitativeInProof_8 (t.n + 1) 1 σ r = σ := by
        rw [quantitativeInProof_8, if_neg (by omega)]
      rw [hlab] at hτ
      dsimp only
      split_ifs <;> first | omega | simp_all
    · have hrN : r = t.n := by omega
      subst hrN
      have hlab : quantitativeInProof_8 (t.n + 1) 1 σ t.n = 1 := by
        rw [quantitativeInProof_8, if_pos rfl]
      rw [hlab] at hτ
      dsimp only
      split_ifs <;> first | omega | simp_all
  · intro τ'
    funext i
    have a1 := hft i
    have a2 := hft (i + Lp)
    simp only [leRfl_2, TendstoFinsetSumCondition.leRfl, TowerConstantsImpl.cardBoundLeRfl, TowerConstantsImpl.cardBound_2]
    split_ifs <;> first | omega | simp_all

end ZeroFreeHalfPlane.Field.QuantitativeImpl
