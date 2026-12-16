module
public import P.GaloisPrimeEstimates.PrimeDigitElements.NeZeroElim
public import P.GaloisPrimeEstimates.PrimeDigitElements.ProjCardSubtypeLe

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.ZeroHomSizeLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof}
  {c : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {p₀ : valuationSubringInProof L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ}

namespace LeUTwoLeTheory

variable (G) in
theorem mulPos_3 : 0 < G.S * G.u * G.B₀ * G.MatrixTraceCondition :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.valuePos_25)
    (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem logNonneg_36 : 0 ≤ Real.log ((G.S * G.u * G.B₀ * G.MatrixTraceCondition : ℕ) : ℝ) :=
  Real.log_nonneg (Nat.one_le_cast.mpr (mulPos_3 G))

variable (w) in
theorem oneLeCard : (1 : ℝ) ≤ Fintype.card w.D :=
  Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr (w.linearIndependentMemSubmodule 1).index_nonempty)

theorem pIdentity_8 (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {t : ℝ}
    (ht : t ≤ ((G.n : ℝ) + 2) * Fintype.card w.D) :
    t * Real.log ((G.S * G.u * G.B₀ * G.MatrixTraceCondition : ℕ) : ℝ) ≤ sc.T :=
  (mul_le_mul_of_nonneg_right ht (logNonneg_36 G)).trans hF.size_le

theorem powLeExp_2 (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {m : ℕ}
    (hm : (m : ℝ) ≤ ((G.n : ℝ) + 2) * Fintype.card w.D) :
    (((G.S * G.u * G.B₀ * G.MatrixTraceCondition) ^ m : ℕ) : ℝ) ≤ Real.exp sc.T := by
  have hP : (0 : ℝ) < ((G.S * G.u * G.B₀ * G.MatrixTraceCondition : ℕ) : ℝ) := by exact_mod_cast mulPos_3 G
  rw [Nat.cast_pow, ← Real.exp_log hP, ← Real.exp_nat_mul, Real.exp_le_exp]
  exact pIdentity_8 hF hm

theorem cardLePow_17 (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {x : ℕ} (hx : 0 < x)
    (hxP : x ≤ G.S * G.u * G.B₀ * G.MatrixTraceCondition) : (Fintype.card w.D : ℝ) * Real.log x ≤ sc.T :=
  calc (Fintype.card w.D : ℝ) * Real.log x
      ≤ (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.MatrixTraceCondition : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hxP))
          (Nat.cast_nonneg _)
    _ ≤ sc.T := pIdentity_8 hF (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (by linarith [(G.n.cast_nonneg : (0 : ℝ) ≤ G.n)]))

theorem logBound_31 (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {h : ℝ} (h0 : 0 ≤ h)
    (hh : 1 + h ≤ ((G.S * G.u * G.B₀ * G.MatrixTraceCondition : ℕ) : ℝ)) : Real.log (1 + h) ≤ sc.T :=
  calc Real.log (1 + h) ≤ Real.log ((G.S * G.u * G.B₀ * G.MatrixTraceCondition : ℕ) : ℝ) := Real.log_le_log (by linarith) hh
    _ = 1 * Real.log ((G.S * G.u * G.B₀ * G.MatrixTraceCondition : ℕ) : ℝ) := (one_mul _).symm
    _ ≤ sc.T := pIdentity_8 hF (by
        nlinarith [oneLeCard w, mul_nonneg (G.n.cast_nonneg : (0 : ℝ) ≤ G.n)
          (zero_le_one.trans (oneLeCard w))])

variable (G) in
theorem algebraMapOneLeMulOfOneLeOfOneLeLe : G.MatrixTraceCondition ≤ G.B₀ := by
  have h1 : (1 : ℝ) ≤ w.algebraMapInProof ^ 4 * G.realInProof_12 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ G.law.one_le) G.hOneLeReal
  have h3 : (G.MatrixTraceCondition : ℝ) ≤ w.algebraMapInProof ^ 4 * G.realInProof_12 * (G.MatrixTraceCondition : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) h1
  exact_mod_cast h3.trans G.hRealBound_3

variable (G) in
theorem submoduleBound_18 (a : ℕ) : G.B₀ ≤ G.submoduleInProof_18 a :=
  le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ G.q₀.2.pos)

variable (G) in
theorem leMulOfOneLeLeftZeroLeLe (m : ℕ) : G.B₀ ≤ G.M m :=
  le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ G.q₀.2.pos)

variable (G) in
theorem submoduleLeMul (a : ℕ) : G.submoduleInProof_18 a ≤ G.S * G.u * G.B₀ * G.MatrixTraceCondition := by
  have hq := G.q₀.2.pos
  have h2 : 2 * G.e * (G.n - a - 1) ≤ 2 * G.e * G.n := Nat.mul_le_mul_left _ (by omega)
  calc G.submoduleInProof_18 a ≤ (G.q₀ : ℕ) ^ (2 * G.e * G.n + G.e) * G.B₀ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (by linarith))
    _ = G.S * G.u * G.B₀ := by rw [pow_add]
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem mulBoundInProof_133 (m : ℕ) : G.M m ≤ G.S * G.u * G.B₀ * G.MatrixTraceCondition := by
  have hq := G.q₀.2.pos
  calc G.M m ≤ G.S * G.B₀ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
    _ ≤ G.S * G.u * G.B₀ :=
        Nat.mul_le_mul_right _ (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ hq))
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem mulBoundInProof_131 : G.MatrixTraceCondition ≤ G.S * G.u * G.B₀ * G.MatrixTraceCondition :=
  le_mul_of_one_le_left (Nat.zero_le _)
    (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.valuePos_25)

variable (G) in
theorem powLePowRightPosLe : G.u ≤ G.s := Nat.pow_le_pow_right G.q₀.2.pos (by omega)

variable (G) in
theorem addLeMul_15 (hn : 0 < G.n) : 1 + G.s ≤ G.S * G.u * G.B₀ * G.MatrixTraceCondition := by
  have hq := G.q₀.2.pos
  have hsS : G.s ≤ G.S := Nat.pow_le_pow_right hq (Nat.le_mul_of_pos_right _ hn)
  have hu2 : 2 ≤ G.u :=
    calc 2 ≤ (G.q₀ : ℕ) := G.q₀.2.two_le
      _ = (G.q₀ : ℕ) ^ 1 := (pow_one _).symm
      _ ≤ G.u := Nat.pow_le_pow_right hq G.oneBound_16
  have hs1 : 1 ≤ G.s := Nat.one_le_pow _ _ hq
  have hm := Nat.mul_le_mul hsS hu2
  calc 1 + G.s ≤ G.S * G.u := by linarith
    _ ≤ G.S * G.u * G.B₀ := le_mul_of_one_le_right (Nat.zero_le _) G.valuePos_25
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem leMulOfOneLeLeftZeroLeOneLe : G.realInProof_12 ≤ (G.u : ℝ) :=
  (le_mul_of_one_le_left (zero_le_one.trans G.hOneLeReal) (one_le_pow₀ G.law.one_le)).trans G.le_u

omit [IsGalois ℚ L] in
theorem numberFieldEqZero : NumberField.house (0 : L) = 0 := by
  simpa using NumberField.house_intCast (K := L) (0 : ℤ)

theorem valueNonneg_105 (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) : 0 ≤ sc.T :=
  le_trans (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hF.card_le

end LeUTwoLeTheory

open LeUTwoLeTheory in
theorem powLeElimSubmodule (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (elimSubmodule_3 G k γ : ℝ) := by
  refine hF.hPowBound_12.trans (Nat.cast_le.mpr ?_)
  rcases γ with a | j
  · exact (algebraMapOneLeMulOfOneLeOfOneLeLe G).trans (submoduleBound_18 G a)
  · exact (algebraMapOneLeMulOfOneLeOfOneLeLe G).trans (leMulOfOneLeLeftZeroLeLe G _)

open LeUTwoLeTheory in
theorem powLeElimSubmodule_2 (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n)
    (γ : Fin k ⊕ Fin (G.n - k)) : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (elimSubmodule_2 G k γ : ℝ) := by
  refine hF.hPowBound_12.trans (Nat.cast_le.mpr ?_)
  rcases γ with a | j
  · exact (algebraMapOneLeMulOfOneLeOfOneLeLe G).trans (submoduleBound_18 G a)
  · by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show elimSubmodule_2 G k (.inr j) = G.submoduleInProof_18 (k + 1 + j) from if_pos h]
      exact (algebraMapOneLeMulOfOneLeOfOneLeLe G).trans (submoduleBound_18 G _)
    · rw [show elimSubmodule_2 G k (.inr j) = G.MatrixTraceCondition from if_neg h]

open LeUTwoLeTheory in
theorem cardBound_54 (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    (Fintype.card w.D : ℝ) * Real.log (elimSubmodule_3 G k γ) ≤ sc.T := by
  rcases γ with a | j
  · exact cardLePow_17 hF (NeZero.pos _) (submoduleLeMul G a)
  · exact cardLePow_17 hF (NeZero.pos _) (mulBoundInProof_133 G _)

open LeUTwoLeTheory in
theorem cardBound_44 (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n)
    (γ : Fin k ⊕ Fin (G.n - k)) : (Fintype.card w.D : ℝ) * Real.log (elimSubmodule_2 G k γ) ≤ sc.T := by
  rcases γ with a | j
  · exact cardLePow_17 hF (NeZero.pos _) (submoduleLeMul G a)
  · by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show elimSubmodule_2 G k (.inr j) = G.submoduleInProof_18 (k + 1 + j) from if_pos h]
      exact cardLePow_17 hF (NeZero.pos _) (submoduleLeMul G _)
    · rw [show elimSubmodule_2 G k (.inr j) = G.MatrixTraceCondition from if_neg h]
      exact cardLePow_17 hF (NeZero.pos _) (mulBoundInProof_131 G)

open LeUTwoLeTheory in
theorem cardBound_50 (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (k : ℕ) :
    (Fintype.card w.D : ℝ) * Real.log (G.submoduleInProof_18 k) ≤ sc.T :=
  cardLePow_17 hF (NeZero.pos _) (submoduleLeMul G k)

open LeUTwoLeTheory in
theorem cardLeExp (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (k : ℕ) :
    (Fintype.card (ZModCarrier_2 G k) : ℝ) ≤ Real.exp sc.T :=
  (Nat.cast_le.mpr (univLeAdd_2 G k)).trans (powLeExp_2 hF (by
    push_cast
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card w.D)]))

open LeUTwoLeTheory in
theorem cardLeExp_2 (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (k : ℕ) :
    (Fintype.card (ZModCarrier_3 G k) : ℝ) ≤ Real.exp sc.T :=
  (Nat.cast_le.mpr (univLeK G k)).trans (powLeExp_2 hF (by
    push_cast
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card w.D)]))

open LeUTwoLeTheory in
theorem elimSubmoduleLeSubmodule_2 (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k))
    (hj : (j : ℕ) = 0) : (elimSubmodule_3 G k (.inr j) : ℝ) * sc.T ^ c ≤ G.submoduleInProof_18 k := by
  have hN : G.submoduleInProof_18 k = G.M (k + 1 + j) * G.u := by
    show (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀ =
      (G.q₀ : ℕ) ^ (2 * G.e * (G.n - (k + 1 + j))) * G.B₀ * (G.q₀ : ℕ) ^ G.e
    rw [hj, add_zero, Nat.sub_sub, pow_add]
    ring
  calc (elimSubmodule_3 G k (.inr j) : ℝ) * sc.T ^ c ≤ (G.M (k + 1 + j) : ℝ) * G.u :=
        mul_le_mul_of_nonneg_left hF.hCardBound_2 (Nat.cast_nonneg _)
    _ = G.submoduleInProof_18 k := by rw [hN]; exact (Nat.cast_mul _ _).symm

open LeUTwoLeTheory in
theorem elimSubmoduleLeSubmodule (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k))
    (hj : (j : ℕ) = 0) : (elimSubmodule_2 G k (.inr j) : ℝ) * sc.T ^ c ≤ G.submoduleInProof_18 k := by
  have hq := G.q₀.2.pos
  have key : elimSubmodule_2 G k (.inr j) * G.u ≤ G.submoduleInProof_18 k := by
    by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show elimSubmodule_2 G k (.inr j) = G.submoduleInProof_18 (k + 1 + j) from if_pos h]
      rw [hj, add_zero] at h ⊢
      have hm : G.n - k - 1 = (G.n - (k + 1) - 1) + 1 := by omega
      show (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (k + 1) - 1)) * G.B₀ * (G.q₀ : ℕ) ^ G.e ≤
        (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
      rw [mul_right_comm, ← pow_add, hm, mul_add_one]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (by linarith))
    · rw [show elimSubmodule_2 G k (.inr j) = G.MatrixTraceCondition from if_neg h]
      have h0 : G.n - k - 1 = 0 := by omega
      calc G.MatrixTraceCondition * G.u ≤ G.B₀ * G.u := Nat.mul_le_mul (algebraMapOneLeMulOfOneLeOfOneLeLe G) le_rfl
        _ = G.submoduleInProof_18 k := by
          show G.B₀ * (G.q₀ : ℕ) ^ G.e = (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
          rw [h0, mul_zero, add_zero, mul_comm]
  calc (elimSubmodule_2 G k (.inr j) : ℝ) * sc.T ^ c ≤ (elimSubmodule_2 G k (.inr j) : ℝ) * G.u :=
        mul_le_mul_of_nonneg_left hF.hCardBound_2 (Nat.cast_nonneg _)
    _ ≤ G.submoduleInProof_18 k := by exact_mod_cast key

theorem cardBound_39 (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) :
    (Fintype.card w.D : ℝ) / G.u ≤ sc.τ / 4 := by
  have h := hF.hCardBound_4
  have hx : 0 ≤ (Fintype.card w.D : ℝ) / G.u := by positivity
  rw [mul_div_assoc] at h
  have hn : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  nlinarith [mul_nonneg hn hx]

theorem cardDivLeDivOfNonnegRightLe (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) : 1 / (G.u : ℝ) ≤ sc.τ / 4 :=
  calc 1 / (G.u : ℝ) ≤ (Fintype.card w.D : ℝ) / G.u :=
        div_le_div_of_nonneg_right (LeUTwoLeTheory.oneLeCard w) (Nat.cast_nonneg _)
    _ ≤ sc.τ / 4 := cardBound_39 hF

open LeUTwoLeTheory in
theorem logBound_90 (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) :
    Real.log (1 + NumberField.house (((G.s : ℕ) : 𝓞 L) : L)) ≤ sc.T := by
  have hh : NumberField.house (((G.s : ℕ) : 𝓞 L) : L) = (G.s : ℝ) := by
    have h := NumberField.house_intCast (K := L) (G.s : ℤ)
    rw [Int.cast_natCast, Nat.abs_cast, Int.cast_natCast] at h
    have e : (((G.s : ℕ) : 𝓞 L) : L) = ((G.s : ℕ) : L) := by first | norm_cast | simp | rfl
    rw [e, h]
  rw [hh]
  exact logBound_31 hF (Nat.cast_nonneg _) (by exact_mod_cast addLeMul_15 G (by omega))

open LeUTwoLeTheory in
theorem logBound_94 (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) {c₀ : ℤ}
    (hc : c₀ = 0 ∨ c₀ = 1) :
    Real.log (1 + NumberField.house (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L)) ≤
      sc.T := by
  have hc1 : ((|c₀| : ℤ) : ℝ) ≤ 1 := by rcases hc with rfl | rfl <;> simp
  have hH : NumberField.house (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L) ≤ G.realInProof_12 := by
    split_ifs
    · exact G.normLeHeight k
    · have e1 : (((G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L) = ((G.π k : 𝓞 L) : L) * ((c₀ : ℤ) : L) := by push_cast; rfl
      rw [e1]
      calc _ ≤ NumberField.house ((G.π k : 𝓞 L) : L) * NumberField.house ((c₀ : ℤ) : L) :=
            NumberField.house_mul_le _ _
        _ ≤ G.realInProof_12 * 1 := by
          rw [NumberField.house_intCast]
          exact mul_le_mul (G.normLeHeight k) hc1 (by positivity) (zero_le_one.trans G.hOneLeReal)
        _ = G.realInProof_12 := mul_one _
  have h0 := NumberField.house_nonneg (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L)
  refine logBound_31 hF h0 ?_
  have hs : (1 : ℝ) + G.s ≤ ((G.S * G.u * G.B₀ * G.MatrixTraceCondition : ℕ) : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_le.mpr (addLeMul_15 G (by omega))
  have hus : (G.u : ℝ) ≤ G.s := Nat.cast_le.mpr (powLePowRightPosLe G)
  linarith [leMulOfOneLeLeftZeroLeOneLe G]

theorem logBound_86 (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) :
    Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T := by
  rw [show (((0 : 𝓞 L)) : L) = 0 from map_zero _, LeUTwoLeTheory.numberFieldEqZero, add_zero, Real.log_one]
  exact LeUTwoLeTheory.valueNonneg_105 hF

end ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.ZeroHomSizeLeTheory
