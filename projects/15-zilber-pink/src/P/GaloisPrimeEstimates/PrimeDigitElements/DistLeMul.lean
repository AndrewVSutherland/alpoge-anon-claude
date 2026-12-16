module
public import P.GaloisPrimeEstimates.PrimeDigitElements.DNotMemAdjoin
public import P.GaloisPrimeEstimates.ModulusChanges.RealHcone
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.PrimeDigitElements.SmallBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : TendstoFinsetSumCondition} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

theorem spanEqZero_7 {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (hu : ∀ i ∈ s, (u i).firstMoment = 0) : (boxSum s u).firstMoment = 0 := by
  unfold boxSum
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).firstMoment = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).firstMoment = 0 := by
    intro l hl
    induction l with
    | nil =>
      show (0 : w.W.M.F).firstMoment = 0
      rw [← RadialMetricAction.valueEqZero_3 (0 : w.W.M.F), L2Filtration.mulIdentity_2]
      simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [L2Filtration.addIdentity, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem cardIdentity_22 (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.cardEqFinrank]
  rw [← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

theorem truncGt (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof)
    (C : MvPolynomialReflMoveIntegerCases g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : valuationSubringInProof L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hnpos : 0 < G.n)
    (submoduleSubmoduleZMod : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc.ω τ' (G.submoduleInProof_18 k) sc.n (C.S r τ').of_applyInProof G₀ G₀ e₀ sc.τ ε₀)
    (Z : ∀ k, MixedSampleSpace → expIdentity w.D (G.submoduleInProof_18 k)) (hZImpl : ∀ k < G.n, IsUniformLocal (Z k)) (V : Fin G.n → MixedSampleSpace → 𝓞 L)
    (hV : ∀ k : Fin G.n, V k = w.submoduleInProof_5 1 (Z k)) :
    w.SubmoduleZModCondition sc (fun i : Fin G.n × (L ≃ₐ[ℚ] L) => (C.S (G.n - i.1) i.2).of_applyInProof) V
      (boxSum (Finset.range G.n ×ˢ Finset.univ) fun mulZeroInProof_2 => (submoduleSubmoduleZMod (G.n - mulZeroInProof_2.1) mulZeroInProof_2.1 mulZeroInProof_2.2).Y (Z mulZeroInProof_2.1)) := by
  classical
  have hε₀ : 0 ≤ ε₀ := le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P)
    ((submoduleSubmoduleZMod (G.n - 0) 0 1).names (Z 0) (hZImpl 0 hnpos))
  have hd0Impl : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := Nat.cast_nonneg _
  have hExpEqAddOneLeExp : sc.T + 1 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  let s : Finset (ℕ × (L ≃ₐ[ℚ] L)) := Finset.range G.n ×ˢ Finset.univ
  let a : Fin G.n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i => (C.S (G.n - i.1) i.2).of_applyInProof
  let e : ℕ × (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) :=
    fun mulZeroInProof_2 => (if h : mulZeroInProof_2.1 < G.n then ⟨mulZeroInProof_2.1, h⟩ else ⟨0, hnpos⟩, mulZeroInProof_2.2)
  have he : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L), e (k, τ') = (⟨k, hk⟩, τ') := by
    intro k hk τ'
    simp only [e, dif_pos hk]
  have hmem : ∀ i ∈ s, i.1 < G.n := fun i hi => Finset.mem_range.1 (Finset.mem_product.1 hi).1
  let J : ∀ i : ℕ × (L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc.ω (e i).2 (G.submoduleInProof_18 i.1) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀ :=
    fun i => submoduleSubmoduleZMod (G.n - ((e i).1 : ℕ)) i.1 i.2
  have hptImpl : (boxSum s fun i => (J i).Y (Z i.1)) =
      boxSum s fun mulZeroInProof_2 => (submoduleSubmoduleZMod (G.n - mulZeroInProof_2.1) mulZeroInProof_2.1 mulZeroInProof_2.2).Y (Z mulZeroInProof_2.1) := by
    refine spanIdentity fun i hi => ?_
    obtain ⟨k, τ'⟩ := i
    show (submoduleSubmoduleZMod (G.n - ((e (k, τ')).1 : ℕ)) k τ').Y (Z k) = _
    rw [he k (hmem _ hi) τ']
  have hinj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := by
    rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
    rw [he k (hmem _ hi), he l (hmem _ hj)] at hij
    simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
    rw [hij.1, hij.2]
  have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0 := by
    rintro ⟨k, τ'⟩ hα
    refine absurd ?_ (hα ((k : ℕ), τ') (Finset.mem_product.2 ⟨Finset.mem_range.2 k.2, Finset.mem_univ _⟩))
    rw [he k k.2]
  have ha : ∀ α, MeasurableCondition sc.n (a α) := fun α => C.measurableConditionOfApply_3 _ _
  have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, cardIdentity_22 w]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hN1 : 1 ≤ (G.n + 1) * Fintype.card w.D := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) w.cardPos.ne')
  have hZ' : ∀ i ∈ s, IsUniformLocal (Z i.1) := fun i hi => hZImpl i.1 (hmem i hi)
  have hV' : ∀ i ∈ s, V (e i).1 = w.submoduleInProof_5 1 (Z i.1) := by
    rintro ⟨k, τ'⟩ hi
    rw [he k (hmem _ hi)]
    exact hV ⟨k, hmem _ hi⟩
  have hRangeEqBy_3 := hF.card_le
  have h1 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by
    push_cast; linarith [hF.share]
  have h2 : 60 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
    push_cast; linarith [hF.hCardBound_6]
  have h3 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ≤ Real.exp sc.T := by
    push_cast; linarith [hRangeEqBy_3, hExpEqAddOneLeExp, hd0Impl]
  have h4 : 50 * w.algebraMapInProof * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by
    push_cast; linarith [hF.hAlgebraMapBound]
  have key := w.spanGt (sc := sc) (q := fun i => G.submoduleInProof_18 i.1) s hcard hN1 e hinj a ha0 ha J
    hF.logBound.2.2.1.2.1 hε₀ (fun i => Z i.1) hZ' V hV' hF.hValuePos_8 h1 h2 hF.hOneBound_3 hF.hLogBound_6 h3 h4
  rw [hptImpl] at key
  exact key

theorem distLeMul_15 (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof)
    (C : MvPolynomialReflMoveIntegerCases g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : valuationSubringInProof L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hnpos : 0 < G.n)
    (submoduleSubmoduleZMod : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc.ω τ' (G.submoduleInProof_18 k) sc.n (C.S r τ').of_applyInProof G₀ G₀ e₀ sc.τ ε₀)
    (γ γ₀ : mixedRenamingGroup)
    (hγ : ∀ k < G.n, moveVar γ (G.X k) = w.submoduleSubfieldZMod 1 (G.X k) fun o => G.icoInProof k * w.submoduleInProof_5 1 G.R o)
    (linkInProof_2 : ∀ k < G.n, eventProbability (fun o => w.submoduleInProof_5 1 (moveVar γ₀ (w.submoduleSubfieldZMod 1 (G.X k) fun o => G.icoInProof k * w.submoduleInProof_5 1 G.R o)) o ≠
      G.small (w.submoduleInProof_5 1 G.R) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ)) :
    dist (boxSum (Finset.range G.n ×ˢ Finset.univ) fun mulZeroInProof_2 => (submoduleSubmoduleZMod (G.n - mulZeroInProof_2.1) mulZeroInProof_2.1 mulZeroInProof_2.2).Y (moveVar γ₀ (moveVar γ (G.X mulZeroInProof_2.1))))
      (boxSum (Finset.range G.n ×ˢ Finset.univ) fun mulZeroInProof_2 =>
        (submoduleSubmoduleZMod (G.n - mulZeroInProof_2.1) mulZeroInProof_2.1 mulZeroInProof_2.2).Y fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.submoduleInProof_18 mulZeroInProof_2.1) (G.small (G.submoduleInProof_73 1) mulZeroInProof_2.1 o)) ≤
      20 * sc.e := by
  classical
  have hω : w.subalgebraInProof sc.ω := hF.logBound.2.2.1.2.1
  have hd1Impl : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.oneLeCard
  have hAlgebraMapLeT : (1 : ℝ) ≤ w.algebraMapInProof := hd1Impl.trans w.cardLeAlgebraMap
  have hc : w.algebraMapInProof ≤ sc.T := by
    have h10Impl : w.algebraMapInProof ^ 10 ≤ sc.T := hF.logBound.2.2.2
    have : w.algebraMapInProof ≤ w.algebraMapInProof ^ 10 := le_self_pow₀ hAlgebraMapLeT (by norm_num)
    linarith
  have htop1 : G.submoduleInProof_73 1 = w.submoduleInProof_5 1 G.R := by
    funext o
    show ((1 : ℤ) : 𝓞 L) * _ = _
    rw [Int.cast_one, one_mul]
  have trdegEqAdd := truncGt w G C hF hnpos submoduleSubmoduleZMod (fun k => moveVar γ₀ (moveVar γ (G.X k)))
    (fun k hk => ((G.unpairPairValuationIdentity hk).locInProof γ).locInProof γ₀) (fun α => w.submoduleInProof_5 1 (moveVar γ₀ (moveVar γ (G.X α)))) (fun α => rfl)
  have trdegEqM := truncGt w G C hF hnpos submoduleSubmoduleZMod (fun k o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.submoduleInProof_18 k) (G.small (G.submoduleInProof_73 1) k o))
    (fun k hk => G.submoduleGt_9 (Or.inr rfl) hk) (fun α => G.small (G.submoduleInProof_73 1) α)
    (fun α => (G.submoduleEqSmall (Or.inr rfl) α.2).symm)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos G.e
  have hCardEqDivLeIff : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ sc.τ * G.u := (div_le_iff₀ hu).1 hF.hCardBound_4
  have hτ1 : sc.τ ≤ 1 := by
    have hT : (0 : ℝ) < sc.T := by linarith [sc.tEqLeSelfPowLe]
    have hEBound : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hT]
      have : sc.e ≤ 1 / sc.T := sc.addLeLog
      have : 1 / sc.T ≤ 1 := by rw [div_le_one hT]; linarith [sc.tEqLeSelfPowLe]
      linarith [sc.tEqLeSelfPowLe]
    exact sc.hPowBound_2.trans (pow_le_one₀ (div_nonneg sc.valuePos.le hT.le) hEBound)
  refine ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SubmoduleZModCondition.filterLeDist w trdegEqAdd trdegEqM hω hc (fun α => ?_) (fun P hP => ?_)
  · have h := linkInProof_2 α α.2
    rw [← hγ α α.2, ← htop1] at h
    refine h.trans ?_
    rw [div_le_iff₀ hu]
    nlinarith
  · have errInProof_14 : P ∈ w.submoduleAddSubmonoid := hω hP
    have hQR : (0 : ℝ) < (G.MatrixTraceCondition : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.MatrixTraceCondition)
    have hByIdentity_40 : (G.MatrixTraceCondition : ℝ) ≤ (G.B₀ : ℝ) := by
      have hB := G.hRealBound_3
      have h4 : (1 : ℝ) ≤ w.algebraMapInProof ^ 4 * G.realInProof_12 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hAlgebraMapLeT) G.hOneLeReal
      have hS : (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ) : ℝ) = (G.MatrixTraceCondition : ℝ) := rfl
      rw [hS] at hB
      nlinarith
    have hh := hF.expIdentityBound P hP
    have hSumMemRange : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
    have hX : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.MatrixTraceCondition : ℝ) ≤ sc.τ / 32 := by
      have e1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.MatrixTraceCondition : ℝ) =
          4 * ((G.n : ℝ) + 1) * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.MatrixTraceCondition : ℝ)) := by ring
      rw [e1] at hh
      have hx0 : 0 ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.MatrixTraceCondition : ℝ) := by positivity
      have hn0Impl : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
      nlinarith
    have logHeightInProof_8 : (P : ℕ) ^ sc.n ≤ G.B₀ := by
      have : ((P : ℕ) : ℝ) ^ sc.n ≤ (G.MatrixTraceCondition : ℝ) := by
        have h' : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ / 32 * G.MatrixTraceCondition := (div_le_iff₀ hQR).1 hX
        nlinarith
      exact_mod_cast this.trans hByIdentity_40
    have hBN : ∀ α : Fin G.n, G.B₀ ≤ G.submoduleInProof_18 α := fun α => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
    have hEvalAddMonoidHomIdentity : IsUniformLocal fun o (α : Fin G.n) => G.X α o := by
      have h0 := G.valuationIdentity_2.comp (cardEqFintypeCardCardSubtype (AddMonoidHom.fst _ _) Prod.fst_surjective)
      exact h0
    obtain ⟨E, hE⟩ := w.zModGt_4 errInProof_14 sc.n (q := fun α : Fin G.n => G.submoduleInProof_18 α) G.B₀ logHeightInProof_8 hBN
      (fun α => moveVar γ₀ (moveVar γ (G.X α))) ((hEvalAddMonoidHomIdentity.locInProof γ).locInProof γ₀)
    have hErrBound : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (G.B₀ : ℝ) ≤ sc.τ / 4 := by
      push_cast
      have hB0 : (0 : ℝ) < G.B₀ := hQR.trans_le hByIdentity_40
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.B₀ : ℝ)
          ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.MatrixTraceCondition : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hQR hByIdentity_40
        _ ≤ sc.τ / 32 := hX
        _ ≤ sc.τ / 4 := by linarith [sc.valuePos_2]
    exact ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans hErrBound⟩

end ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData
