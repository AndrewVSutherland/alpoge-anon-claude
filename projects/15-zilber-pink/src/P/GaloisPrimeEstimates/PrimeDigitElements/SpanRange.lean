module
public import P.GaloisPrimeEstimates.PrimeDigitElements.SignIdentityWittVectorCondition
public import P.GaloisPrimeEstimates.ModulusChanges.RealHcone
public import P.GaloisPrimeEstimates.PrimeDigitElements.SmallBound
public import P.GaloisPrimeEstimates.ModulusChanges.SpanGt
public import P.GaloisPrimeEstimates.PrimeDigitElements.ToFunInr
public import P.GaloisPrimeEstimates.PrimeDigitElements.DNotMemAdjoin

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) {G₀ e₀ ε₀ : ℝ}
  (a : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)

def spanUniv_24 (Jm : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc.ω τ' (G.M k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  boxSum Finset.univ fun τ' => (Jm G.n 0 τ').Y fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M 0) (G.factorialBound 0 o)

def spanRange_17 (Jm : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc.ω τ' (G.M k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  boxSum ((Finset.range G.n \ {0}) ×ˢ Finset.univ) fun mulZeroInProof_2 =>
    (Jm (G.n - mulZeroInProof_2.1) mulZeroInProof_2.1 mulZeroInProof_2.2).Y fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M mulZeroInProof_2.1) (G.factorialBound mulZeroInProof_2.1 o)

theorem distLeMul_45 {g : TendstoFinsetSumCondition} {p₀ : valuationSubringInProof L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ} (C : MvPolynomialReflMoveIntegerCases g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ}
    (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hn0Impl : 0 < G.n)
    (Jm : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc.ω τ' (G.M k) sc.n (C.S r τ').of_applyInProof G₀ G₀ e₀ sc.τ ε₀) :
    dist (G.spanRange_11 w (fun r τ' => (C.S r τ').of_applyInProof) Jm)
      (G.spanUniv_24 w (fun r τ' => (C.S r τ').of_applyInProof) Jm ⊞₂ G.spanRange_17 w (fun r τ' => (C.S r τ').of_applyInProof) Jm) ≤
      20 * sc.e := by
  classical
  have hω : w.subalgebraInProof sc.ω := hF.logBound.2.2.1.2.1
  have hd1Impl : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.oneLeCard
  have hd0Impl : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by linarith
  have hAlgebraMapLeT : (1 : ℝ) ≤ w.algebraMapInProof := hd1Impl.trans w.cardLeAlgebraMap
  have hc : w.algebraMapInProof ≤ sc.T := by
    have h10Impl : w.algebraMapInProof ^ 10 ≤ sc.T := hF.logBound.2.2.2
    have : w.algebraMapInProof ≤ w.algebraMapInProof ^ 10 := le_self_pow₀ hAlgebraMapLeT (by norm_num)
    linarith
  have hMem_20 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.cardEqFinrank, ← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  have hExpEqAddOneLeExp : sc.T + 1 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  let subringInProof_16 : ∀ k, MixedSampleSpace → expIdentity w.D (G.M k) := fun k o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M k) (G.factorialBound k o)
  have insertOnePoint : ∀ k, k ≤ G.n → IsUniformLocal (subringInProof_16 k) := fun k hk => G.factorialBoundGt hk
  have hε₀ : 0 ≤ ε₀ := le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P)
    ((Jm (G.n - 0) 0 1).names (subringInProof_16 0) (insertOnePoint 0 (Nat.zero_le _)))
  let a : Fin G.n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i => (C.S (G.n - i.1) i.2).of_applyInProof
  let V : Fin G.n → MixedSampleSpace → 𝓞 L := fun α => G.factorialBound α
  let e : ℕ × (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) :=
    fun mulZeroInProof_2 => (if h : mulZeroInProof_2.1 < G.n then ⟨mulZeroInProof_2.1, h⟩ else ⟨0, hn0Impl⟩, mulZeroInProof_2.2)
  have he : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L), e (k, τ') = (⟨k, hk⟩, τ') := by
    intro k hk τ'
    simp only [e, dif_pos hk]
  let J : ∀ i : ℕ × (L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc.ω (e i).2 (G.M i.1) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀ :=
    fun i => Jm (G.n - ((e i).1 : ℕ)) i.1 i.2
  have ha : ∀ α, MeasurableCondition sc.n (a α) := fun α => C.measurableConditionOfApply_3 _ _
  have hN1 : 1 ≤ (G.n + 1) * Fintype.card w.D := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) w.cardPos.ne')
  have hRangeEqBy_3 := hF.card_le
  have h1 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by
    push_cast; linarith [hF.share]
  have h3 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ≤ Real.exp sc.T := by
    push_cast; linarith [hRangeEqBy_3, hExpEqAddOneLeExp, hd0Impl]
  have hJ2 : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L),
      (J (k, τ')).Y (subringInProof_16 k) = (Jm (G.n - k) k τ').Y (subringInProof_16 k) := by
    intro k hk τ'
    show (Jm (G.n - ((e (k, τ')).1 : ℕ)) k τ').Y (subringInProof_16 k) = _
    rw [he k hk τ']
  have h2 : 60 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
    push_cast; linarith [hF.hCardBound_6]
  have h4 : 50 * w.algebraMapInProof * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by
    push_cast; linarith [hF.hAlgebraMapBound]
  have trdegEqAdd : w.SubmoduleZModCondition sc a V (G.spanRange_11 w (fun r τ' => (C.S r τ').of_applyInProof) Jm) := by
    let s : Finset (ℕ × (L ≃ₐ[ℚ] L)) := Finset.range G.n ×ˢ Finset.univ
    have hmem : ∀ i ∈ s, i.1 < G.n := fun i hi => Finset.mem_range.1 (Finset.mem_product.1 hi).1
    have hptImpl : (boxSum s fun i => (J i).Y (subringInProof_16 i.1)) = G.spanRange_11 w (fun r τ' => (C.S r τ').of_applyInProof) Jm := by
      refine spanIdentity fun i hi => ?_
      obtain ⟨k, τ'⟩ := i
      exact hJ2 k (hmem _ hi) τ'
    have hinj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := by
      rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
      rw [he k (hmem _ hi), he l (hmem _ hj)] at hij
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
      rw [hij.1, hij.2]
    have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0 := by
      rintro ⟨k, τ'⟩ hα
      refine absurd ?_ (hα ((k : ℕ), τ') (Finset.mem_product.2 ⟨Finset.mem_range.2 k.2, Finset.mem_univ _⟩))
      rw [he k k.2]
    have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
      rw [Finset.card_product, Finset.card_range, Finset.card_univ, hMem_20]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hZ' : ∀ i ∈ s, IsUniformLocal (subringInProof_16 i.1) := fun i hi => insertOnePoint i.1 (hmem i hi).le
    have hV' : ∀ i ∈ s, V (e i).1 = w.submoduleInProof_5 1 (subringInProof_16 i.1) := by
      rintro ⟨k, τ'⟩ hi
      rw [he k (hmem _ hi)]
      exact (G.factorialBoundIdentity_2 (hmem _ hi).le).symm
    have key := w.spanGt (sc := sc) (q := fun i => G.M i.1) s hcard hN1 e hinj a ha0 ha J
      hω hε₀ (fun i => subringInProof_16 i.1) hZ' V hV' hF.hValuePos_8 h1 h2 hF.hOneBound_3 hF.hLogBound_6 h3 h4
    rw [hptImpl] at key
    exact key
  have trdegEqM : w.SubmoduleZModCondition sc a V
      (G.spanUniv_24 w (fun r τ' => (C.S r τ').of_applyInProof) Jm ⊞₂ G.spanRange_17 w (fun r τ' => (C.S r τ').of_applyInProof) Jm) := by
    let s₂ : Finset (ℕ × (L ≃ₐ[ℚ] L)) := (Finset.range G.n \ {0}) ×ˢ Finset.univ
    have hmem2Impl : ∀ i ∈ s₂, i.1 < G.n ∧ i.1 ≠ 0 := by
      intro i hi
      have h := (Finset.mem_product.1 hi).1
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at h
      exact h
    let e₁ : (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) := fun τ' => (⟨0, hn0Impl⟩, τ')
    let J₁ : ∀ τ' : L ≃ₐ[ℚ] L, w.NeZeroSubmoduleZModDigitsData sc.ω (e₁ τ').2 (G.M 0) sc.n (a (e₁ τ')) G₀ G₀ e₀ sc.τ ε₀ :=
      fun τ' => Jm G.n 0 τ'
    have hClsBound : (boxSum s₂ fun i => (J i).Y (subringInProof_16 i.1)) = G.spanRange_17 w (fun r τ' => (C.S r τ').of_applyInProof) Jm := by
      refine spanIdentity fun i hi => ?_
      obtain ⟨k, τ'⟩ := i
      exact hJ2 k (hmem2Impl _ hi).1 τ'
    have hWiIdentity : (boxSum Finset.univ fun τ' => (J₁ τ').Y (subringInProof_16 0)) = G.spanUniv_24 w (fun r τ' => (C.S r τ').of_applyInProof) Jm :=
      rfl
    have he₁ : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ∀ j ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        e₁ i = e₁ j → i = j := by
      intro i _ j _ hij
      simp only [e₁, Prod.mk.injEq] at hij
      exact hij.2
    have he₂ : ∀ i ∈ s₂, ∀ j ∈ s₂, e i = e j → i = j := by
      rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
      rw [he k (hmem2Impl _ hi).1, he l (hmem2Impl _ hj).1] at hij
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
      rw [hij.1, hij.2]
    have hMem_47 : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ∀ j ∈ s₂, e₁ i ≠ e j := by
      rintro τ' _ ⟨k, τ''⟩ hj hij
      rw [he k (hmem2Impl _ hj).1] at hij
      simp only [e₁, Prod.mk.injEq, Fin.mk.injEq] at hij
      exact (hmem2Impl _ hj).2 hij.1.symm
    have ha0 : ∀ α, (∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), e₁ i ≠ α) → (∀ j ∈ s₂, e j ≠ α) → a α = 0 := by
      rintro ⟨k, τ'⟩ h₁ h₂
      by_cases hk : (k : ℕ) = 0
      · refine absurd ?_ (h₁ τ' (Finset.mem_univ _))
        simp only [e₁, Prod.mk.injEq, and_true]
        exact Fin.ext hk.symm
      · refine absurd ?_ (h₂ ((k : ℕ), τ') (Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩))
        · rw [he k k.2]
        · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
          exact ⟨k.2, hk⟩
    have hcard : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card + s₂.card ≤ (G.n + 1) * Fintype.card w.D := by
      have hs2Impl : s₂.card ≤ G.n * Fintype.card w.D := by
        rw [Finset.card_product, Finset.card_univ, hMem_20]
        refine Nat.mul_le_mul_right _ ?_
        exact (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_range _).le
      rw [Finset.card_univ, hMem_20]
      nlinarith
    have hV₁ : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), V (e₁ i).1 = w.submoduleInProof_5 1 (subringInProof_16 0) :=
      fun _ _ => (G.factorialBoundIdentity_2 (Nat.zero_le _)).symm
    have hV₂ : ∀ i ∈ s₂, V (e i).1 = w.submoduleInProof_5 1 (subringInProof_16 i.1) := by
      rintro ⟨k, τ'⟩ hi
      rw [he k (hmem2Impl _ hi).1]
      exact (G.factorialBoundIdentity_2 (hmem2Impl _ hi).1.le).symm
    have h2' : 3600 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
      push_cast; linarith [hF.hCardBound_7]
    have h4Impl : (50 * w.algebraMapInProof * ((((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G := by
      push_cast; linarith [hF.hAlgebraMapBound_4]
    have key := ZeroFreeHalfPlane.Field.QuantitativeImpl.ApproxNamesTheory.spanGt_5 w (sc := sc) (q₁ := fun _ => G.M 0)
      (q₂ := fun i => G.M i.1) Finset.univ s₂ hcard hN1 e₁ e he₁ he₂ hMem_47 a ha0 ha J₁ J hω hε₀
      (fun _ => subringInProof_16 0) (fun _ _ => insertOnePoint 0 (Nat.zero_le _)) (fun i => subringInProof_16 i.1)
      (fun i hi => insertOnePoint i.1 (hmem2Impl i hi).1.le) V hV₁ hV₂ hF.hValuePos_8 h1 h2' hF.hOneBound_3 hF.hLogBound_6 h3 h4Impl
    rw [hWiIdentity, hClsBound] at key
    exact key
  refine ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SubmoduleZModCondition.filterLeDist w trdegEqAdd trdegEqM hω hc (fun α => ?_)
    (ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.ValMkPiSplitAtTheory.zModGtFactorialBound w G hF hn0Impl)
  have h0 : eventProbability (fun o => V α o ≠ V α o) = 0 := by
    exact ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.valueEqZero_28 fun o h => h rfl
  rw [h0]
  linarith [sc.valuePos_2]

end ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData
