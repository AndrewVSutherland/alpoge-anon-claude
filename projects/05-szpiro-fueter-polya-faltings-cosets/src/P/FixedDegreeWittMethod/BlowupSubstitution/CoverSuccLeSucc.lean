module
public import P.FixedDegreeWittMethod.BlowupSubstitution.LiftCondition
public import P.FixedDegreeWittMethod.BlowupSubstitution.FinCover
public import P.FixedDegreeWittMethod.BlowupSubstitution.HomogeneousNeZero
public import P.FixedDegreeWittMethod.BlowupSubstitution.ArgUnfold
public import P.FixedDegreeWittMethod.BlowupSubstitution.ArithmeticSubmoduleMatrix2

@[expose] public section

namespace Arithmetic.WittVectorMethod.ArithmeticCondition_3
open Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.NumberFieldSide Arithmetic.WittVectorMethod.NumberFieldSide.FuncCoordsTheory

def submoduleExtInl (b : ℕ) : ℕ := (3 * factorialInProof_100 b + 2) * (b + 1) ^ (b + 1) + 2 * factorialInProof_100 b + (b + 1) * b + 2 * b + 1

theorem Bounded.mono {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : Bounded g P) (hg : g ≤ g') : Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem NatDegreeBoundedDegreeCondition.mono {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ} (h : NatDegreeBoundedDegreeCondition g q) (hg : g ≤ g') :
    NatDegreeBoundedDegreeCondition g' q :=
  ⟨h.1.trans hg, fun k => (h.2 k).mono hg⟩

theorem CardBoundedDegreeCondition.mono {γ Φ B : Type} {s : ℕ} {𝓜 : ModelInProof γ s Φ B} {g g' : ℕ} (h : CardBoundedDegreeCondition g 𝓜) (hg : g ≤ g') :
    CardBoundedDegreeCondition g' 𝓜 :=
  ⟨h.1.mono hg, h.2.1.mono hg, fun f => (h.2.2.1 f).mono hg, fun f => (h.2.2.2.1 f).mono hg,
    fun β => (h.2.2.2.2 β).mono hg⟩

theorem cardBound_33 (Φ B : Type) [Fintype Φ] [Fintype B] {s b N : ℕ} (hs : s ≤ b) (hΦ : Fintype.card Φ ≤ N)
    (hB : Fintype.card B ≤ N) : Fintype.card (ArithmeticHyperbolicCarrier Φ B s b) ≤ (3 * N + 2) * (b + 1) ^ (b + 1) := by
  have hp : (b + 1) ^ (s + 1) ≤ (b + 1) ^ (b + 1) := Nat.pow_le_pow_right b.succ_pos (Nat.succ_le_succ hs)
  have hc : Fintype.card (ArithmeticHyperbolicCarrier Φ B s b) = (2 + Fintype.card Φ * 2 + Fintype.card B) * (b + 1) ^ (s + 1) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_option]
    ring
  rw [hc]
  exact Nat.mul_le_mul (by omega) hp

theorem liftCondition_9 : LiftCondition_13 submoduleExtInl := by
  intro zilberPinkHeightsIdentity finrankBound_3 hV d G hKMembership_2 s S 𝓜 X b m J t L _ _ _ ϑ w β τ βi hs hsdImpl hdb hX hsmImpl hJImpl hat ht hw hsum
  obtain ⟨𝒢, -, hbdImpl, cover⟩ := haveIRange (ArithmeticSubmoduleMatrixCarrier_2 d s S) S s b
  obtain ⟨𝓖, hCover_6, c, hspImpl, hc⟩ := cover X 𝓜 hsmImpl
  have hsbImpl : s ≤ b := hsdImpl.trans hdb
  have hΦ : Fintype.card (ArithmeticSubmoduleMatrixCarrier_2 d s S) ≤ factorialInProof_100 b := cardLeFactorial_2 hdb hsbImpl S
  have hB : Fintype.card S ≤ factorialInProof_100 b :=
    (Fintype.card_le_of_injective (fun β' : S => (inrFinsuppMembership β' 0 : ArithmeticSubmoduleMatrixCarrier_2 d s S))
      fun _ _ h => by simpa [inrFinsuppMembership] using h).trans hΦ
  have hγ := cardBound_33 (ArithmeticSubmoduleMatrixCarrier_2 d s S) S hsbImpl hΦ hB
  have h₁ : (s + 1) * b ≤ (b + 1) * b := Nat.mul_le_mul_right b (Nat.succ_le_succ hsbImpl)
  have h₂ : (b + 1) * b = b ^ 2 + b := by ring
  have h₃ : (3 * factorialInProof_100 b + 2) * (b + 1) ^ (b + 1) + 2 * factorialInProof_100 b + (b + 1) * b + 2 * b + 1 = submoduleExtInl b := rfl
  generalize (3 * factorialInProof_100 b + 2) * (b + 1) ^ (b + 1) = A at hγ h₃
  have h₄ : (s + 1) * b + 1 ≤ submoduleExtInl b := by linarith [Nat.zero_le A, Nat.zero_le (factorialInProof_100 b)]
  have h₅ : b ^ 2 + 1 ≤ submoduleExtInl b := by linarith [Nat.zero_le A, Nat.zero_le (factorialInProof_100 b)]
  have isIntegralInProof_181 := hV _ _ _ s 𝓖 b (submoduleExtInl b) m hs (hs.trans_le hsbImpl) (by linarith [Nat.zero_le ((b + 1) * b)])
    ((hbdImpl 𝓖 hCover_6).mono h₄)
  have hN : 2 * (finrankBound_3 (submoduleExtInl b) m + finrankBound_3 (submoduleExtInl b) m * b ^ 2) ≤ 2 * finrankBoundSize submoduleExtInl finrankBound_3 b m :=
    Nat.mul_le_mul_left 2 <|
      calc finrankBound_3 (submoduleExtInl b) m + finrankBound_3 (submoduleExtInl b) m * b ^ 2 = finrankBound_3 (submoduleExtInl b) m * (b ^ 2 + 1) := by ring
        _ ≤ (finrankBound_3 (submoduleExtInl b) m + 1) * submoduleExtInl b := Nat.mul_le_mul (Nat.le_succ _) h₅
  obtain ⟨H, H0, HsImpl, expSym_6⟩ := TreeNatCastNeZeroTheory.treeLog argUnfold hspImpl hc hX isIntegralInProof_181 hN hJImpl hat ht hw hsum
  exact ⟨H, H0, ⟨HsImpl.1.trans (hKMembership_2 b), HsImpl.2⟩, expSym_6⟩

end Arithmetic.WittVectorMethod.ArithmeticCondition_3
